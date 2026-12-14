-- Prove2me | solution 1 for KeylQIT.Cloning.eq_7_19
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:20:09.079278+00:00
-- url     : https://prove2.me/submissions/28c3e38a-ed79-4954-bd8b-efc868631d98

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model
import Definitions.hex_46.hex_df.Def_KeylQIT_Cloning_Basic
import Definitions.hex_bd.hex_1a.Def_KeylQIT_Cloning_Symmetrization

open MixedCloning.Optimal

open KeylQIT.Cloning

namespace P2M_696e4d56

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate

/-- generalized tensor product -/
def tprod {a : Type} {n : ℕ} (X : Fin n → Op a) : Op (Word a n) :=
  fun i j => ∏ t, X t (i t) (j t)

lemma tensorPower_eq_tprod {a : Type} (n : ℕ) (X : Op a) :
    tensorPower n X = tprod (fun _ : Fin n => X) := rfl

lemma tprod_mul {a : Type} [Fintype a] {n : ℕ} (X Y : Fin n → Op a) :
    tprod X * tprod Y = tprod (fun t => X t * Y t) := by
  ext i j
  simp only [tprod, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp [Finset.prod_mul_distrib]

lemma tprod_conjTranspose {a : Type} {n : ℕ} (X : Fin n → Op a) :
    (tprod X)ᴴ = tprod (fun t => (X t)ᴴ) := by
  ext i j
  simp [tprod, Matrix.conjTranspose_apply]

lemma atSite_eq_tprod {d M : ℕ} (j : Fin M) (σ : Op (Fin d)) :
    atSite j σ = tprod (Function.update (fun _ => (1 : Op (Fin d))) j σ) := by
  classical
  ext i i'
  simp only [atSite, tprod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl (fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)])]
  simp only [Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : ∀ t, t ≠ j → i t = i' t
  · rw [if_pos h, if_pos (fun t ht => h t (Finset.ne_of_mem_erase ht)), mul_one]
  · rw [if_neg h, if_neg (fun h' => h (fun t ht => h' t (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩))),
      mul_zero]

lemma perm_conj {a : Type} [Fintype a] {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Op (Word a n)) :
    permMatrix n p * B * (permMatrix n p)ᴴ = Matrix.of fun i j => B (i ∘ p) (j ∘ p) := by
  classical
  have hP : ∀ i k : Word a n, permMatrix (a := a) n p i k = if k = i ∘ p then 1 else 0 := by
    intro i k
    simp only [permMatrix]
    congr 1
    apply propext
    constructor
    · rintro rfl; ext t; simp
    · rintro rfl; ext t; simp
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hP, Matrix.of_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma perm_conj' {a : Type} [Fintype a] {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Op (Word a n)) :
    (permMatrix n p)ᴴ * B * permMatrix n p = Matrix.of fun i j => B (i ∘ p.symm) (j ∘ p.symm) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma perm_conj_tensorPower {a : Type} [Fintype a] {n : ℕ} (p : Equiv.Perm (Fin n)) (X : Op a) :
    permMatrix n p * tensorPower n X * (permMatrix n p)ᴴ = tensorPower n X := by
  rw [perm_conj]
  ext i j
  simp only [Matrix.of_apply, tensorPower, Function.comp]
  exact Equiv.prod_comp p (fun t => X (i t) (j t))

lemma perm_conj'_tensorPower {a : Type} [Fintype a] {n : ℕ} (p : Equiv.Perm (Fin n)) (X : Op a) :
    (permMatrix n p)ᴴ * tensorPower n X * permMatrix n p = tensorPower n X := by
  rw [perm_conj']
  ext i j
  simp only [Matrix.of_apply, tensorPower, Function.comp]
  exact Equiv.prod_comp p.symm (fun t => X (i t) (j t))

lemma perm_conj'_atSite {d M : ℕ} (q : Equiv.Perm (Fin M)) (j : Fin M) (σ : Op (Fin d)) :
    (permMatrix M q)ᴴ * atSite j σ * permMatrix M q = atSite (q.symm j) σ := by
  rw [perm_conj']
  ext i i'
  simp only [Matrix.of_apply, atSite, Function.comp]
  have hiff : (∀ t, t ≠ j → i (q.symm t) = i' (q.symm t)) ↔ (∀ s, s ≠ q.symm j → i s = i' s) := by
    constructor
    · intro h s hs
      have hqs : q s ≠ j := by
        intro hc; apply hs; rw [← hc]; simp
      have := h (q s) hqs
      simpa using this
    · intro h t ht
      apply h
      intro hc; apply ht
      have := congrArg q hc
      simpa using this
  by_cases h : ∀ t, t ≠ j → i (q.symm t) = i' (q.symm t)
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

lemma unitary_conj_tensorPower {a : Type} [Fintype a] {n : ℕ} (U X : Op a) :
    tensorPower n U * tensorPower n X * (tensorPower n U)ᴴ = tensorPower n (U * X * Uᴴ) := by
  simp only [tensorPower_eq_tprod, tprod_conjTranspose, tprod_mul]

lemma unitary_conj_atSite {d M : ℕ} (U σ : Op (Fin d)) (hU : U * Uᴴ = 1) (j : Fin M) :
    tensorPower M U * atSite j σ * (tensorPower M U)ᴴ = atSite j (U * σ * Uᴴ) := by
  classical
  simp only [atSite_eq_tprod, tensorPower_eq_tprod, tprod_conjTranspose, tprod_mul]
  congr 1
  funext t
  by_cases ht : t = j
  · subst ht; simp
  · simp [Function.update_of_ne ht, hU]

lemma trace_conj_mul {m n : Type} [Fintype m] [Fintype n] (V : Matrix m n ℂ) (Z : Matrix m m ℂ)
    (ρ : Matrix n n ℂ) : (Vᴴ * Z * V * ρ).trace = (Z * (V * ρ * Vᴴ)).trace := by
  rw [show Vᴴ * Z * V * ρ = Vᴴ * (Z * V * ρ) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

lemma pure_mulVec {d : ℕ} (U : Op (Fin d)) (ψ : Fin d → ℂ) :
    U * MixedCloning.Optimal.pure ψ * Uᴴ = MixedCloning.Optimal.pure (U *ᵥ ψ) := by
  have h1 : MixedCloning.Optimal.pure ψ = Matrix.vecMulVec ψ (star ψ) := by
    ext i j; simp [MixedCloning.Optimal.pure, Matrix.vecMulVec_apply]
  have h2 : MixedCloning.Optimal.pure (U *ᵥ ψ) = Matrix.vecMulVec (U *ᵥ ψ) (star (U *ᵥ ψ)) := by
    ext i j; simp [MixedCloning.Optimal.pure, Matrix.vecMulVec_apply]
  rw [h1, h2, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

lemma normSq_mulVec {d : ℕ} (U : Op (Fin d)) (hU : Uᴴ * U = 1) (ψ : Fin d → ℂ) :
    ∑ i, Complex.normSq ((U *ᵥ ψ) i) = ∑ i, Complex.normSq (ψ i) := by
  have key : ∀ v : Fin d → ℂ, ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) = star v ⬝ᵥ v := by
    intro v
    simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.normSq_eq_conj_mul_self]
    simp [Complex.star_def]
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

lemma unitary_mul_star {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Op (Fin d)) * (U : Op (Fin d))ᴴ = 1 := by
  have := U.2
  rw [Matrix.mem_unitaryGroup_iff] at this
  simpa [Matrix.star_eq_conjTranspose] using this

lemma star_mul_unitary {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Op (Fin d))ᴴ * (U : Op (Fin d)) = 1 := by
  have := U.2
  rw [Matrix.mem_unitaryGroup_iff'] at this
  simpa [Matrix.star_eq_conjTranspose] using this

lemma integrand_one {d N M : ℕ} (inp tgt : (Fin d → ℂ) → Op (Fin d))
    (hinp : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) ψ,
      (U : Op (Fin d)) * inp ψ * (U : Op (Fin d))ᴴ = inp ((U : Op (Fin d)) *ᵥ ψ))
    (htgt : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) ψ,
      (U : Op (Fin d)) * tgt ψ * (U : Op (Fin d))ᴴ = tgt ((U : Op (Fin d)) *ᵥ ψ))
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) (p : Equiv.Perm (Fin N))
    (q : Equiv.Perm (Fin M)) (U : Matrix.unitaryGroup (Fin d) ℂ) (j : Fin M) (ψ : Fin d → ℂ) :
    (alphaAct p (betaAct q (gammaAct U T)) (atSite j (tgt ψ)) * tensorPower N (inp ψ)).trace =
    (T (atSite (q.symm j) (tgt ((U : Op (Fin d)) *ᵥ ψ))) *
      tensorPower N (inp ((U : Op (Fin d)) *ᵥ ψ))).trace := by
  simp only [alphaAct, betaAct, gammaAct]
  rw [trace_conj_mul, perm_conj_tensorPower, trace_conj_mul, unitary_conj_tensorPower, hinp,
    perm_conj'_atSite, unitary_conj_atSite _ _ (unitary_mul_star U), htgt]

lemma integrand_all {d N M : ℕ} (inp tgt : (Fin d → ℂ) → Op (Fin d))
    (hinp : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) ψ,
      (U : Op (Fin d)) * inp ψ * (U : Op (Fin d))ᴴ = inp ((U : Op (Fin d)) *ᵥ ψ))
    (htgt : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) ψ,
      (U : Op (Fin d)) * tgt ψ * (U : Op (Fin d))ᴴ = tgt ((U : Op (Fin d)) *ᵥ ψ))
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) (p : Equiv.Perm (Fin N))
    (q : Equiv.Perm (Fin M)) (U : Matrix.unitaryGroup (Fin d) ℂ) (ψ : Fin d → ℂ) :
    (alphaAct p (betaAct q (gammaAct U T)) (tensorPower M (tgt ψ)) * tensorPower N (inp ψ)).trace =
    (T (tensorPower M (tgt ((U : Op (Fin d)) *ᵥ ψ))) *
      tensorPower N (inp ((U : Op (Fin d)) *ᵥ ψ))).trace := by
  simp only [alphaAct, betaAct, gammaAct]
  rw [trace_conj_mul, perm_conj_tensorPower, trace_conj_mul, unitary_conj_tensorPower, hinp,
    perm_conj'_tensorPower, unitary_conj_tensorPower, htgt]

lemma continuous_tensorPower' {a : Type} [Fintype a] (n : ℕ) :
    Continuous (fun X : Op a => tensorPower n X) := by
  apply continuous_matrix
  intro i j
  simp only [tensorPower]
  exact continuous_finsetProd _ fun t _ => (continuous_id.matrix_elem (i t) (j t))

lemma continuous_atSite' {d M : ℕ} (j : Fin M) : Continuous (fun σ : Op (Fin d) => atSite j σ) := by
  apply continuous_matrix
  intro i i'
  simp only [atSite]
  split_ifs
  · exact continuous_id.matrix_elem _ _
  · exact continuous_const

lemma continuous_of_isLinearMap' {m n : Type} [Fintype m] [Fintype n]
    (T : Matrix m m ℂ → Matrix n n ℂ) (hT : IsLinearMap ℂ T) : Continuous T :=
  (IsLinearMap.mk' T hT).continuous_of_finiteDimensional

lemma continuous_B {d N M : ℕ} (T : Op (Word (Fin d) M) → Op (Word (Fin d) N))
    (hT : IsLinearMap ℂ T) (p : Equiv.Perm (Fin N)) (q : Equiv.Perm (Fin M))
    (A : Op (Word (Fin d) M)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => alphaAct p (betaAct q (gammaAct U T)) A) := by
  have hTc := continuous_of_isLinearMap' T hT
  have hU : Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => (U : Op (Fin d))) :=
    continuous_subtype_val
  have hWN := (continuous_tensorPower' (a := Fin d) N).comp hU
  have hWM := (continuous_tensorPower' (a := Fin d) M).comp hU
  simp only [alphaAct, betaAct, gammaAct]
  apply Continuous.matrix_mul _ continuous_const
  apply Continuous.matrix_mul continuous_const
  apply Continuous.matrix_mul _ hWN
  apply Continuous.matrix_mul hWN.matrix_conjTranspose
  apply hTc.comp
  apply Continuous.matrix_mul _ hWM.matrix_conjTranspose
  exact hWM.matrix_mul continuous_const

lemma integrable_of_cont {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : Matrix.unitaryGroup (Fin d) ℂ → E) (hf : Continuous f) : Integrable f (haar d) :=
  hf.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _))

lemma avg_ge {d N M : ℕ} (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) (hT : IsLinearMap ℂ T)
    (A : Op (Word (Fin d) M)) (ρ : Op (Word (Fin d) N)) (m : ℝ)
    (hm : ∀ (p : Equiv.Perm (Fin N)) (q : Equiv.Perm (Fin M)) (U : Matrix.unitaryGroup (Fin d) ℂ),
      m ≤ (alphaAct p (betaAct q (gammaAct U T)) A * ρ).trace.re) :
    m ≤ (symmetrize T A * ρ).trace.re := by
  set B : Equiv.Perm (Fin N) → Equiv.Perm (Fin M) → Matrix.unitaryGroup (Fin d) ℂ →
    Op (Word (Fin d) N) := fun p q U => alphaAct p (betaAct q (gammaAct U T)) A with hBdef
  set c : ℂ := ((Nat.factorial N * Nat.factorial M : ℕ) : ℂ) with hc
  set Bavg : Matrix.unitaryGroup (Fin d) ℂ → Op (Word (Fin d) N) :=
    fun U => c⁻¹ • ∑ p, ∑ q, B p q U with hBavg
  have hBc : ∀ p q, Continuous (B p q) := fun p q => continuous_B T hT p q A
  have hBavgc : Continuous Bavg :=
    (continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => hBc p q).const_smul c⁻¹
  have hA : ∀ x y, symmetrize T A x y = ∫ U, Bavg U x y ∂haar d := by
    intro x y
    simp only [symmetrize, Matrix.of_apply, hBavg, Matrix.smul_apply, Matrix.sum_apply,
      smul_eq_mul]
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ (fun p _ => ?_)]
    · apply Finset.sum_congr rfl; intro p _
      rw [integral_finsetSum _ (fun q _ => ?_)]
      exact integrable_of_cont _ ((hBc p q).matrix_elem x y)
    · exact integrable_of_cont _ (continuous_finsetSum _ fun q _ => (hBc p q).matrix_elem x y)
  have htr : ∀ X : Op (Word (Fin d) N), (X * ρ).trace = ∑ x, ∑ y, X x y * ρ y x := by
    intro X; simp [Matrix.trace, Matrix.mul_apply]
  have hB : (symmetrize T A * ρ).trace = ∫ U, (Bavg U * ρ).trace ∂haar d := by
    rw [htr]; simp_rw [htr]
    rw [integral_finsetSum _ (fun x _ => ?_)]
    · apply Finset.sum_congr rfl; intro x _
      rw [integral_finsetSum _ (fun y _ => ?_)]
      · apply Finset.sum_congr rfl; intro y _
        rw [integral_mul_const, hA]
      · exact integrable_of_cont _ ((hBavgc.matrix_elem x y).mul continuous_const)
    · exact integrable_of_cont _
        (continuous_finsetSum _ fun y _ => (hBavgc.matrix_elem x y).mul continuous_const)
  have hg : Continuous (fun U => (Bavg U * ρ).trace) :=
    (hBavgc.matrix_mul continuous_const).matrix_trace
  have hre : (∫ U, (Bavg U * ρ).trace ∂haar d).re = ∫ U, (Bavg U * ρ).trace.re ∂haar d := by
    have := integral_re (𝕜 := ℂ) (integrable_of_cont _ hg) (μ := haar d)
    simpa using this.symm
  rw [hB, hre]
  have hD : ∀ U, m ≤ (Bavg U * ρ).trace.re := by
    intro U
    have h1 : (Bavg U * ρ).trace = c⁻¹ * ∑ p, ∑ q, (B p q U * ρ).trace := by
      simp only [hBavg, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul, Matrix.trace_sum,
        smul_eq_mul]
    have hc' : c⁻¹ = (((Nat.factorial N * Nat.factorial M : ℕ) : ℝ)⁻¹ : ℝ) := by
      rw [hc]; push_cast; rfl
    rw [h1, hc', Complex.re_ofReal_mul, Complex.re_sum]
    simp only [Complex.re_sum]
    have hsum : ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin M), m ≤
        ∑ p, ∑ q, (B p q U * ρ).trace.re :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hm p q U
    have hcount : ∑ p : Equiv.Perm (Fin N), ∑ q : Equiv.Perm (Fin M), m =
        ((Nat.factorial N * Nat.factorial M : ℕ) : ℝ) * m := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_perm]
      ring
    have hpos : (0 : ℝ) < ((Nat.factorial N * Nat.factorial M : ℕ) : ℝ) := by
      have := Nat.factorial_pos N; have := Nat.factorial_pos M; positivity
    rw [hcount] at hsum
    rw [le_inv_mul_iff₀ hpos]
    exact hsum
  calc m = ∫ _U, m ∂haar d := by simp
    _ ≤ ∫ U, (Bavg U * ρ).trace.re ∂haar d :=
        integral_mono (integrable_const m)
          (integrable_of_cont _ (Complex.continuous_re.comp hg)) hD

lemma isCompact_unit (d : ℕ) : IsCompact {ψ : Fin d → ℂ | ∑ i, Complex.normSq (ψ i) = 1} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_eq (continuous_finsetSum _ fun i _ =>
      Complex.continuous_normSq.comp (continuous_apply i)) continuous_const
  · apply (Metric.isBounded_closedBall (x := (0 : Fin d → ℂ)) (r := 1)).subset
    intro ψ hψ
    simp only [Set.mem_ofPred_eq] at hψ
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : Complex.normSq (ψ i) ≤ 1 := hψ ▸ Finset.single_le_sum
      (fun j _ => Complex.normSq_nonneg (ψ j)) (Finset.mem_univ i)
    have h2 : ‖ψ i‖ ^ 2 ≤ 1 := by rwa [Complex.sq_norm]
    nlinarith [norm_nonneg (ψ i)]

/-- the rotated unit vector -/
def rot {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (ψ : UnitVec d) : UnitVec d :=
  ⟨(U : Op (Fin d)) *ᵥ ψ.1, by rw [normSq_mulVec _ (star_mul_unitary U)]; exact ψ.2⟩

lemma fidOne_le {d N M : ℕ} (inp tgt : (Fin d → ℂ) → Op (Fin d))
    (hinpc : Continuous inp) (htgtc : Continuous tgt)
    (hinp : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) ψ,
      (U : Op (Fin d)) * inp ψ * (U : Op (Fin d))ᴴ = inp ((U : Op (Fin d)) *ᵥ ψ))
    (htgt : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) ψ,
      (U : Op (Fin d)) * tgt ψ * (U : Op (Fin d))ᴴ = tgt ((U : Op (Fin d)) *ᵥ ψ))
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) (hT : IsLinearMap ℂ T) :
    fidOne inp tgt T ≤ fidOne inp tgt (symmetrize T) := by
  have hTc := continuous_of_isLinearMap' T hT
  unfold fidOne
  set f : Fin M × UnitVec d → ℝ := fun p =>
    (T (atSite p.1 (tgt p.2.1)) * tensorPower N (inp p.2.1)).trace.re with hf
  have hbdd : BddBelow (Set.range f) := by
    have hcont : ∀ j : Fin M, Continuous (fun ψ : Fin d → ℂ =>
        (T (atSite j (tgt ψ)) * tensorPower N (inp ψ)).trace.re) := by
      intro j
      exact Complex.continuous_re.comp (((hTc.comp ((continuous_atSite' j).comp htgtc)).matrix_mul
        ((continuous_tensorPower' N).comp hinpc)).matrix_trace)
    have hb : ∀ j : Fin M, BddBelow ((fun ψ : Fin d → ℂ =>
        (T (atSite j (tgt ψ)) * tensorPower N (inp ψ)).trace.re) ''
          {ψ | ∑ i, Complex.normSq (ψ i) = 1}) :=
      fun j => (isCompact_unit d).bddBelow_image (hcont j).continuousOn
    choose b hb' using hb
    refine ⟨-(∑ j, |b j|), ?_⟩
    rintro _ ⟨⟨j, ψ⟩, rfl⟩
    have h1 : b j ≤ f (j, ψ) := hb' j (Set.mem_image_of_mem _ ψ.2)
    have h2 : -(∑ j, |b j|) ≤ b j := by
      have := Finset.single_le_sum (fun j _ => abs_nonneg (b j)) (Finset.mem_univ j)
      linarith [neg_abs_le (b j)]
    linarith
  rcases isEmpty_or_nonempty (Fin M × UnitVec d) with hE | hNE
  · simp [Real.iInf_of_isEmpty]
  · apply le_ciInf
    rintro ⟨j, ψ⟩
    apply avg_ge T hT
    intro p q U
    rw [integrand_one inp tgt hinp htgt T p q U j ψ.1]
    exact ciInf_le hbdd (q.symm j, rot U ψ)

lemma fidAll_le {d N M : ℕ} (inp tgt : (Fin d → ℂ) → Op (Fin d))
    (hinpc : Continuous inp) (htgtc : Continuous tgt)
    (hinp : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) ψ,
      (U : Op (Fin d)) * inp ψ * (U : Op (Fin d))ᴴ = inp ((U : Op (Fin d)) *ᵥ ψ))
    (htgt : ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) ψ,
      (U : Op (Fin d)) * tgt ψ * (U : Op (Fin d))ᴴ = tgt ((U : Op (Fin d)) *ᵥ ψ))
    (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)) (hT : IsLinearMap ℂ T) :
    fidAll inp tgt T ≤ fidAll inp tgt (symmetrize T) := by
  have hTc := continuous_of_isLinearMap' T hT
  unfold fidAll
  set f : UnitVec d → ℝ := fun ψ =>
    (T (tensorPower M (tgt ψ.1)) * tensorPower N (inp ψ.1)).trace.re with hf
  have hbdd : BddBelow (Set.range f) := by
    have hcont : Continuous (fun ψ : Fin d → ℂ =>
        (T (tensorPower M (tgt ψ)) * tensorPower N (inp ψ)).trace.re) := by
      exact Complex.continuous_re.comp (((hTc.comp ((continuous_tensorPower' M).comp htgtc)).matrix_mul
        ((continuous_tensorPower' N).comp hinpc)).matrix_trace)
    obtain ⟨b, hb⟩ := (isCompact_unit d).bddBelow_image hcont.continuousOn
    refine ⟨b, ?_⟩
    rintro _ ⟨ψ, rfl⟩
    exact hb (Set.mem_image_of_mem _ ψ.2)
  rcases isEmpty_or_nonempty (UnitVec d) with hE | hNE
  · simp [Real.iInf_of_isEmpty]
  · apply le_ciInf
    intro ψ
    apply avg_ge T hT
    intro p q U
    rw [integrand_all inp tgt hinp htgt T p q U ψ.1]
    exact ciInf_le hbdd (rot U ψ)

lemma cont_pure (d : ℕ) : Continuous (fun ψ : Fin d → ℂ => MixedCloning.Optimal.pure ψ) := by
  apply continuous_matrix
  intro i j
  simp only [MixedCloning.Optimal.pure]
  exact (continuous_apply i).mul (Complex.continuous_conj.comp (continuous_apply j))

lemma cov_pure (d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) (ψ : Fin d → ℂ) :
    (U : Op (Fin d)) * MixedCloning.Optimal.pure ψ * (U : Op (Fin d))ᴴ =
      MixedCloning.Optimal.pure ((U : Op (Fin d)) *ᵥ ψ) :=
  pure_mulVec _ ψ

lemma cont_depol (d : ℕ) (ϑ : ℝ) : Continuous (fun ψ : Fin d → ℂ => depolarized d ϑ ψ) := by
  unfold depolarized
  exact ((cont_pure d).const_smul (ϑ : ℂ)).add continuous_const

lemma cov_depol (d : ℕ) (ϑ : ℝ) (U : Matrix.unitaryGroup (Fin d) ℂ) (ψ : Fin d → ℂ) :
    (U : Op (Fin d)) * depolarized d ϑ ψ * (U : Op (Fin d))ᴴ =
      depolarized d ϑ ((U : Op (Fin d)) *ᵥ ψ) := by
  unfold depolarized
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, pure_mulVec]
  congr 2
  convert unitary_mul_star U using 2

lemma cont_unot : Continuous (fun ψ : Fin 2 → ℂ => unot ψ) := by
  unfold unot
  exact continuous_const.sub (cont_pure 2)

lemma cov_unot (U : Matrix.unitaryGroup (Fin 2) ℂ) (ψ : Fin 2 → ℂ) :
    (U : Op (Fin 2)) * unot ψ * (U : Op (Fin 2))ᴴ = unot ((U : Op (Fin 2)) *ᵥ ψ) := by
  unfold unot
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, pure_mulVec]
  congr 1
  convert unitary_mul_star U using 2

end P2M_696e4d56

theorem solution :
    (∀ (d N M : ℕ) (T : Op (Word (Fin d) M) → Op (Word (Fin d) N)), IsChannel T →
      Fc1 T ≤ Fc1 (symmetrize T) ∧ FcAll T ≤ FcAll (symmetrize T) ∧
      ∀ ϑ : ℝ, FR1 ϑ T ≤ FR1 ϑ (symmetrize T) ∧ FRAll ϑ T ≤ FRAll ϑ (symmetrize T)) ∧
    (∀ (N M : ℕ) (T : Op (Word (Fin 2) M) → Op (Word (Fin 2) N)), IsChannel T →
      Ftheta1 T ≤ Ftheta1 (symmetrize T) ∧ FthetaAll T ≤ FthetaAll (symmetrize T)) := by
  refine ⟨fun d N M T hT => ⟨?_, ?_, fun ϑ => ⟨?_, ?_⟩⟩, fun N M T hT => ⟨?_, ?_⟩⟩
  · exact P2M_696e4d56.fidOne_le _ _ (P2M_696e4d56.cont_pure d) (P2M_696e4d56.cont_pure d)
      (P2M_696e4d56.cov_pure d) (P2M_696e4d56.cov_pure d) T hT.1
  · exact P2M_696e4d56.fidAll_le _ _ (P2M_696e4d56.cont_pure d) (P2M_696e4d56.cont_pure d)
      (P2M_696e4d56.cov_pure d) (P2M_696e4d56.cov_pure d) T hT.1
  · exact P2M_696e4d56.fidOne_le _ _ (P2M_696e4d56.cont_depol d ϑ) (P2M_696e4d56.cont_pure d)
      (P2M_696e4d56.cov_depol d ϑ) (P2M_696e4d56.cov_pure d) T hT.1
  · exact P2M_696e4d56.fidAll_le _ _ (P2M_696e4d56.cont_depol d ϑ) (P2M_696e4d56.cont_pure d)
      (P2M_696e4d56.cov_depol d ϑ) (P2M_696e4d56.cov_pure d) T hT.1
  · exact P2M_696e4d56.fidOne_le _ _ (P2M_696e4d56.cont_pure 2) P2M_696e4d56.cont_unot
      (P2M_696e4d56.cov_pure 2) P2M_696e4d56.cov_unot T hT.1
  · exact P2M_696e4d56.fidAll_le _ _ (P2M_696e4d56.cont_pure 2) P2M_696e4d56.cont_unot
      (P2M_696e4d56.cov_pure 2) P2M_696e4d56.cov_unot T hT.1

