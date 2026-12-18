-- Prove2me | solution 1 for CloningCopy.lemma_S5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:21:13.535642+00:00
-- url     : https://prove2.me/submissions/d1d09e96-215a-4962-898e-9aae78d22d99

import Mathlib
import Definitions.hex_22.hex_e6.Def_CloningCopy_Cloning
import Theorems.hex_a9.hex_7b.Thm_FuchsThesis_Broadcast_eq_4_57
import Theorems.hex_63.hex_1b.Thm_MayersBC_fuchs_caves

noncomputable section

open MixedCloning.Optimal
open scoped Matrix ComplexOrder

open CloningCopy
attribute [local instance] Classical.propDecidable

/-! ## Tensor powers and permutation matrices -/

section TP
open Matrix

lemma s5_tp_mul {a : Type} [Fintype a] (n : ℕ) (A B : Op a) :
    tensorPower n A * tensorPower n B = tensorPower n (A * B) := by
  ext i j
  simp only [tensorPower, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

lemma s5_tp_conjTranspose {a : Type} (n : ℕ) (A : Op a) :
    (tensorPower n A)ᴴ = tensorPower n Aᴴ := by
  ext i j
  simp [tensorPower, conjTranspose_apply]

lemma s5_tp_one {a : Type} [DecidableEq a] (n : ℕ) : tensorPower n (1 : Op a) = 1 := by
  ext i j
  change (∏ t, (1 : Op a) (i t) (j t)) = (1 : Op (Word a n)) i j
  simp only [Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, i t ≠ j t := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

lemma s5_tp_unitary {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) (U : Op a)
    (hU : Uᴴ * U = 1) : (tensorPower n U)ᴴ * tensorPower n U = 1 := by
  rw [s5_tp_conjTranspose, s5_tp_mul, hU, s5_tp_one]

lemma s5_tp_unitary' {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) (U : Op a)
    (hU : U * Uᴴ = 1) : tensorPower n U * (tensorPower n U)ᴴ = 1 := by
  rw [s5_tp_conjTranspose, s5_tp_mul, hU, s5_tp_one]

lemma s5_tp_conj {a : Type} [Fintype a] (n : ℕ) (U ρ : Op a) :
    tensorPower n (U * ρ * Uᴴ) = tensorPower n U * tensorPower n ρ * (tensorPower n U)ᴴ := by
  rw [s5_tp_conjTranspose, s5_tp_mul, s5_tp_mul]

lemma s5_tp_trace {a : Type} [Fintype a] (m : ℕ) (A : Op a) :
    (tensorPower m A).trace = A.trace ^ m := by
  rw [← Fin.prod_const]
  simp only [Matrix.trace, Matrix.diag, tensorPower]
  rw [Fintype.prod_sum]

lemma s5_pm_mul_left {a : Type} [Fintype a] (n : ℕ) (p : Equiv.Perm (Fin n))
    (M : Op (Word a n)) (i j : Word a n) :
    (permMatrix (a := a) n p * M) i j = M (i ∘ p) j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (i ∘ p)]
  · have : i = (i ∘ p) ∘ p.symm := by ext t; simp
    simp only [permMatrix]
    rw [if_pos this, one_mul]
  · intro k hk
    simp only [permMatrix]
    rw [if_neg, zero_mul]
    intro h
    apply hk
    rw [h]
    ext t
    simp

lemma s5_pm_mul_right {a : Type} [Fintype a] (n : ℕ) (p : Equiv.Perm (Fin n))
    (M : Op (Word a n)) (i j : Word a n) :
    (M * permMatrix (a := a) n p) i j = M i (j ∘ p.symm) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (j ∘ p.symm)]
  · simp [permMatrix]
  · intro k hk
    simp [permMatrix, hk]

lemma s5_pm_comm_tp {a : Type} [Fintype a] (n : ℕ) (p : Equiv.Perm (Fin n)) (A : Op a) :
    permMatrix (a := a) n p * tensorPower n A = tensorPower n A * permMatrix (a := a) n p := by
  ext i j
  rw [s5_pm_mul_left, s5_pm_mul_right]
  change (∏ t, A (i (p t)) (j t)) = ∏ t, A (i t) (j (p.symm t))
  rw [← Equiv.prod_comp p (fun t => A (i t) (j (p.symm t)))]
  simp

lemma s5_pm_unitary {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) (p : Equiv.Perm (Fin n)) :
    (permMatrix (a := a) n p)ᴴ * permMatrix (a := a) n p = 1 := by
  ext i j
  rw [s5_pm_mul_right, conjTranspose_apply, Matrix.one_apply]
  simp only [permMatrix]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    · simp
    · intro h2
      apply h
      ext t
      have := congrFun h2 (p t)
      simpa using this.symm

lemma s5_pm_unitary' {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) (p : Equiv.Perm (Fin n)) :
    permMatrix (a := a) n p * (permMatrix (a := a) n p)ᴴ = 1 :=
  mul_eq_one_comm.mp (s5_pm_unitary n p)

lemma s5_pm_mul {a : Type} [Fintype a] (n : ℕ) (p q : Equiv.Perm (Fin n)) :
    permMatrix (a := a) n p * permMatrix (a := a) n q = permMatrix (a := a) n (p * q) := by
  ext i j
  rw [s5_pm_mul_left]
  simp only [permMatrix]
  congr 1
  apply propext
  constructor
  · intro h
    ext x
    have := congrFun h (p.symm x)
    simpa [Equiv.Perm.mul_def] using this
  · intro h
    ext y
    have := congrFun h (p y)
    simpa [Equiv.Perm.mul_def] using this

lemma s5_pm_tp_conj {a : Type} [Fintype a] [DecidableEq a] (n : ℕ) (p : Equiv.Perm (Fin n))
    (ρ : Op a) :
    permMatrix (a := a) n p * tensorPower n ρ * (permMatrix (a := a) n p)ᴴ = tensorPower n ρ := by
  rw [s5_pm_comm_tp, Matrix.mul_assoc, s5_pm_unitary', Matrix.mul_one]

end TP

/-! ## Channels -/

section Chan
open Matrix

lemma s5_isChannel_of {ι κ K : Type} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι]
    (Φ : QAlgorithms.Superop ι κ) (F : K → Matrix κ ι ℂ) (hF : ∑ k, (F k)ᴴ * F k = 1)
    (hΦ : ∀ X, Φ X = ∑ k, F k * X * (F k)ᴴ) : QAlgorithms.IsChannel Φ := by
  let e := Fintype.equivFin K
  refine ⟨Fintype.card K, fun j => F (e.symm j), ?_, ?_⟩
  · unfold QAlgorithms.IsKrausFamily
    rw [e.symm.sum_comp (fun k => (F k)ᴴ * F k)]
    exact hF
  · intro X
    unfold QAlgorithms.krausApply
    rw [hΦ X]
    exact (e.symm.sum_comp (fun k => F k * X * (F k)ᴴ)).symm

lemma s5_channel_state {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Φ : QAlgorithms.Superop ι κ) (hΦ : QAlgorithms.IsChannel Φ) (X : Matrix ι ι ℂ)
    (hX : IsState X) : IsState (Φ X) := by
  obtain ⟨m, E, hE, hΦE⟩ := hΦ
  rw [hΦE]
  unfold QAlgorithms.krausApply
  refine ⟨Matrix.posSemidef_sum _ fun j _ => hX.1.mul_mul_conjTranspose_same (E j), ?_⟩
  rw [Matrix.trace_sum]
  have : ∀ j, (E j * X * (E j)ᴴ).trace = ((E j)ᴴ * E j * X).trace := by
    intro j
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  unfold QAlgorithms.IsKrausFamily at hE
  rw [hE, Matrix.one_mul]
  exact hX.2

lemma s5_mixture {ι κ I : Type} [Fintype ι] [Fintype κ] [Fintype I] [DecidableEq ι] [DecidableEq κ]
    (Φ : QAlgorithms.Superop ι κ) (hΦ : QAlgorithms.IsChannel Φ) (w : I → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (A : I → Matrix κ κ ℂ) (B : I → Matrix ι ι ℂ)
    (hA : ∀ i, (A i)ᴴ * A i = 1) (hB : ∀ i, (B i)ᴴ * B i = 1) :
    QAlgorithms.IsChannel (fun X => ∑ i, ((w i : ℝ) : ℂ) • (A i * Φ (B i * X * (B i)ᴴ) * (A i)ᴴ)) := by
  obtain ⟨m, E, hE, hΦE⟩ := hΦ
  unfold QAlgorithms.IsKrausFamily at hE
  refine s5_isChannel_of _
    (fun q : I × Fin m => ((Real.sqrt (w q.1) : ℝ) : ℂ) • (A q.1 * E q.2 * B q.1)) ?_ ?_
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ i, ∑ j : Fin m, (((Real.sqrt (w i) : ℝ) : ℂ) • (A i * E j * B i))ᴴ *
        (((Real.sqrt (w i) : ℝ) : ℂ) • (A i * E j * B i)) = ((w i : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
      intro i
      have hs : star (((Real.sqrt (w i) : ℝ) : ℂ)) * ((Real.sqrt (w i) : ℝ) : ℂ) = ((w i : ℝ) : ℂ) := by
        rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 i)]
      have h2 : ∀ j : Fin m, (((Real.sqrt (w i) : ℝ) : ℂ) • (A i * E j * B i))ᴴ *
          (((Real.sqrt (w i) : ℝ) : ℂ) • (A i * E j * B i)) =
          ((w i : ℝ) : ℂ) • ((B i)ᴴ * ((E j)ᴴ * E j) * B i) := by
        intro j
        rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]
        congr 1
        rw [conjTranspose_mul, conjTranspose_mul]
        calc (B i)ᴴ * ((E j)ᴴ * (A i)ᴴ) * (A i * E j * B i)
            = (B i)ᴴ * ((E j)ᴴ * ((A i)ᴴ * A i) * E j) * B i := by simp only [Matrix.mul_assoc]
          _ = (B i)ᴴ * ((E j)ᴴ * E j) * B i := by rw [hA i, Matrix.mul_one]
      simp only [h2]
      rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hE, Matrix.mul_one, hB i]
    simp only [h1]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hw1, Complex.ofReal_one, one_smul]
  · intro X
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΦE]
    unfold QAlgorithms.krausApply
    rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hgen : ∀ (c : ℂ) (Nm : Matrix κ ι ℂ), (c • Nm) * X * (c • Nm)ᴴ =
        (c * star c) • (Nm * X * Nmᴴ) := by
      intro c Nm
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hgen]
    have hs : ((Real.sqrt (w i) : ℝ) : ℂ) * star (((Real.sqrt (w i) : ℝ) : ℂ)) = ((w i : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 i)]
    rw [hs]
    congr 1
    rw [conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- Kraus operators from a positive semidefinite Choi-type matrix. -/
lemma s5_kraus_of_psd {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (G : Matrix (κ × ι) (κ × ι) ℂ) (hG : G.PosSemidef) :
    ∃ F : (κ × ι) → Matrix κ ι ℂ, ∀ X : Matrix ι ι ℂ,
      (Matrix.of fun a b => ∑ c, ∑ e, X c e * G (a, c) (b, e)) = ∑ k, F k * X * (F k)ᴴ := by
  have hH : G.IsHermitian := hG.1
  have hspec : ∀ x y, G x y = ∑ k, (hH.eigenvectorUnitary : Matrix (κ × ι) (κ × ι) ℂ) x k *
      (hH.eigenvalues k : ℂ) * star ((hH.eigenvectorUnitary : Matrix (κ × ι) (κ × ι) ℂ) y k) := by
    intro x y
    conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
    simp [Matrix.mul_diagonal, Matrix.star_apply]
  set V := (hH.eigenvectorUnitary : Matrix (κ × ι) (κ × ι) ℂ) with hV
  set F : (κ × ι) → Matrix κ ι ℂ := fun k => Matrix.of fun a c =>
    ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) * V (a, c) k with hFdef
  refine ⟨F, fun X => ?_⟩
  ext a b
  have hk : ∀ k, (F k * X * (F k)ᴴ) a b =
      ∑ c, ∑ e, X c e * (V (a, c) k * (hH.eigenvalues k : ℂ) * star (V (b, e) k)) := by
    intro k
    have hl : 0 ≤ hH.eigenvalues k := hG.eigenvalues_nonneg k
    have hs : ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) * ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) =
        (hH.eigenvalues k : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hl]
    simp only [Matrix.mul_apply, conjTranspose_apply, hFdef, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    have hst : star (((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ)) =
        ((Real.sqrt (hH.eigenvalues k) : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal]
    rw [star_mul', hst]
    linear_combination (X c e * V (a, c) k * star (V (b, e) k)) * hs
  rw [Matrix.of_apply, Matrix.sum_apply]
  simp only [hk, hspec, Finset.mul_sum]
  have e1 : (∑ k : κ × ι, ∑ c : ι, ∑ e : ι,
      X c e * (V (a, c) k * (hH.eigenvalues k : ℂ) * star (V (b, e) k))) =
      ∑ c : ι, ∑ k : κ × ι, ∑ e : ι,
      X c e * (V (a, c) k * (hH.eigenvalues k : ℂ) * star (V (b, e) k)) := Finset.sum_comm
  rw [e1]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact Finset.sum_comm

lemma s5_kraus_tp_of_trace {ι κ K : Type} [Fintype ι] [Fintype κ] [Fintype K] [DecidableEq ι]
    (F : K → Matrix κ ι ℂ) (h : ∀ X : Matrix ι ι ℂ, (∑ k, F k * X * (F k)ᴴ).trace = X.trace) :
    ∑ k, (F k)ᴴ * F k = 1 := by
  have h2 : ∀ X : Matrix ι ι ℂ, ((∑ k, (F k)ᴴ * F k) * X).trace = X.trace := by
    intro X
    rw [← h X, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  ext i j
  have := h2 (Matrix.single j i 1)
  rw [Matrix.trace_mul_single, MulOpposite.op_one, one_smul] at this
  rw [this, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij]
    simp [Matrix.trace, Ne.symm hij]

end Chan

/-! ## Fidelity: symmetry, unitary invariance, concavity -/

section Fid
open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

lemma s5_rootFidelity_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    0 ≤ QAlgorithms.rootFidelity X Y := by
  unfold QAlgorithms.rootFidelity
  have h : (0 : Matrix ι ι ℂ) ≤ cfc Real.sqrt (cfc Real.sqrt X * Y * cfc Real.sqrt X) :=
    cfc_nonneg (fun x _ => Real.sqrt_nonneg x)
  have ht := (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg
  exact (Complex.nonneg_iff.mp ht).1

lemma s5_fid_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    0 ≤ fidelity X Y := by
  unfold fidelity; positivity

lemma s5_fid_symm {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Op ι) (hX : X.PosSemidef)
    (hY : Y.PosSemidef) : fidelity X Y = fidelity Y X := by
  unfold fidelity
  rw [(FuchsThesis.Broadcast.eq_4_57 X Y hX hY 1 (one_mem _)).1]

lemma s5_fid_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Op ι) (hX : X.PosSemidef)
    (hY : Y.PosSemidef) (W : Op ι) (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    fidelity (W * X * Wᴴ) (W * Y * Wᴴ) = fidelity X Y := by
  unfold fidelity
  rw [(FuchsThesis.Broadcast.eq_4_57 X Y hX hY W hW).2]

lemma s5_trace_mul_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (M X : Matrix ι ι ℂ)
    (hM : M.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (M * X).trace.re := by
  have hSsa : IsSelfAdjoint (CFC.sqrt M) := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg M)
  have hSh : (CFC.sqrt M)ᴴ = CFC.sqrt M := hSsa.star_eq
  have hSS : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
  have htr : (M * X).trace = (CFC.sqrt M * X * (CFC.sqrt M)ᴴ).trace := by
    rw [hSh]
    conv_lhs => rw [← hSS]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hpsd : (CFC.sqrt M * X * (CFC.sqrt M)ᴴ).PosSemidef := hX.mul_mul_conjTranspose_same _
  rw [htr]
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

lemma s5_state_mix {ι I : Type} [Fintype ι] [Fintype I] (σ : I → Op ι)
    (hσ : ∀ i, IsState (σ i)) (w : I → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    IsState (∑ i, ((w i : ℝ) : ℂ) • σ i) := by
  refine ⟨Matrix.posSemidef_sum _ fun i _ => (hσ i).1.smul (Complex.zero_le_real.mpr (hw0 i)), ?_⟩
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, (hσ _).2, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, hw1, Complex.ofReal_one]

/-- Concavity of the squared fidelity in its second argument, for finite mixtures. -/
lemma s5_concave_fin {ι I : Type} [Fintype ι] [DecidableEq ι] [Fintype I] (ρ : Op ι)
    (hρ : IsState ρ) (σ : I → Op ι) (hσ : ∀ i, IsState (σ i)) (w : I → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ i, c ≤ fidelity ρ (σ i)) : c ≤ fidelity ρ (∑ i, ((w i : ℝ) : ℂ) • σ i) := by
  have hτ := s5_state_mix σ hσ w hw0 hw1
  set τ := ∑ i, ((w i : ℝ) : ℂ) • σ i with hτdef
  obtain ⟨m, M, hM, hMeq⟩ := (MayersBC.fuchs_caves ρ τ hρ hτ).2
  have hp : ∀ j, 0 ≤ (M j * ρ).trace.re := fun j => s5_trace_mul_nonneg _ _ (hM.1 j) hρ.1
  have hqi : ∀ j i, 0 ≤ (M j * σ i).trace.re := fun j i => s5_trace_mul_nonneg _ _ (hM.1 j) (hσ i).1
  have hq : ∀ j, (M j * τ).trace.re = ∑ i, w i * (M j * σ i).trace.re := by
    intro j
    rw [hτdef, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hbound : ∀ i, Real.sqrt c ≤
      ∑ j, Real.sqrt ((M j * ρ).trace.re * (M j * σ i).trace.re) := by
    intro i
    have h3 : Real.sqrt c ≤ QAlgorithms.rootFidelity ρ (σ i) :=
      (Real.sqrt_le_sqrt (hc i)).trans_eq (Real.sqrt_sq (s5_rootFidelity_nonneg _ _))
    exact h3.trans ((MayersBC.fuchs_caves _ _ hρ (hσ i)).1 M hM)
  have hjensen : ∀ j, ∑ i, w i * Real.sqrt ((M j * ρ).trace.re * (M j * σ i).trace.re) ≤
      Real.sqrt ((M j * ρ).trace.re * (M j * τ).trace.re) := by
    intro j
    have h := (Real.strictConcaveOn_sqrt.concaveOn).le_map_sum (t := Finset.univ) (w := w)
      (p := fun i => (M j * ρ).trace.re * (M j * σ i).trace.re) (fun i _ => hw0 i)
      (by simpa using hw1) (fun i _ => mul_nonneg (hp j) (hqi j i))
    simp only [smul_eq_mul] at h
    rw [hq j, Finset.mul_sum]
    have hsw : ∑ i, (M j * ρ).trace.re * (w i * (M j * σ i).trace.re) =
        ∑ i, w i * ((M j * ρ).trace.re * (M j * σ i).trace.re) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [hsw]
    exact h
  have hfinal : Real.sqrt c ≤ QAlgorithms.rootFidelity ρ τ := by
    rw [← hMeq]
    calc Real.sqrt c = ∑ i, w i * Real.sqrt c := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i, w i * ∑ j, Real.sqrt ((M j * ρ).trace.re * (M j * σ i).trace.re) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (hw0 i)
      _ = ∑ j, ∑ i, w i * Real.sqrt ((M j * ρ).trace.re * (M j * σ i).trace.re) := by
          simp only [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ j, Real.sqrt ((M j * ρ).trace.re * (M j * τ).trace.re) :=
          Finset.sum_le_sum fun j _ => hjensen j
      _ = FuchsVdGraaf.bhattacharyya (MayersBC.outcomeDist M ρ) (MayersBC.outcomeDist M τ) := rfl
  show c ≤ QAlgorithms.rootFidelity ρ τ ^ 2
  calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg c) hfinal 2

lemma s5_map_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (T : E →ₗ[ℝ] F) {f : α → E} (hf : Integrable f μ) :
    T (∫ x, f x ∂μ) = ∫ x, T (f x) ∂μ := by
  have h := (LinearMap.toContinuousLinearMap T).integral_comp_comm hf
  simpa only [LinearMap.coe_toContinuousLinearMap'] using h.symm

lemma s5_integral_sqrt_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → ℝ) (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    (hsf : Integrable (fun x => Real.sqrt (f x)) μ) :
    ∫ x, Real.sqrt (f x) ∂μ ≤ Real.sqrt (∫ x, f x ∂μ) :=
  (Real.strictConcaveOn_sqrt.concaveOn).le_map_integral Real.continuous_sqrt.continuousOn
    isClosed_Ici (Filter.Eventually.of_forall hf0) hf hsf

lemma s5_isClosed_state {ι : Type} [Fintype ι] : IsClosed {X : Op ι | IsState X} := by
  have hset : {X : Op ι | IsState X} =
      ({X | Xᴴ = X} ∩ ⋂ x : ι → ℂ, {X | 0 ≤ star x ⬝ᵥ (X *ᵥ x)}) ∩ {X | X.trace = 1} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, QAlgorithms.IsDensityMatrix,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [hset]
  refine IsClosed.inter (IsClosed.inter
    (isClosed_eq continuous_id.matrix_conjTranspose continuous_id)
    (isClosed_iInter fun x => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const))))
    (isClosed_eq continuous_id.matrix_trace continuous_const)

lemma s5_convex_state {ι : Type} [Fintype ι] : Convex ℝ {X : Op ι | IsState X} := by
  intro X hX Y hY s t hs ht hst
  obtain ⟨hX1, hX2⟩ : IsState X := hX
  obtain ⟨hY1, hY2⟩ : IsState Y := hY
  show IsState (s • X + t • Y)
  refine ⟨(hX1.smul hs).add (hY1.smul ht), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX2, hY2, ← add_smul, hst, one_smul]

lemma s5_isClosed_psd {ι : Type} [Fintype ι] : IsClosed {X : Matrix ι ι ℂ | X.PosSemidef} := by
  have hset : {X : Matrix ι ι ℂ | X.PosSemidef} =
      {X | Xᴴ = X} ∩ ⋂ x : ι → ℂ, {X | 0 ≤ star x ⬝ᵥ (X *ᵥ x)} := by
    ext X
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [hset]
  exact IsClosed.inter (isClosed_eq continuous_id.matrix_conjTranspose continuous_id)
    (isClosed_iInter fun x => isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))

lemma s5_convex_psd {ι : Type} [Fintype ι] : Convex ℝ {X : Matrix ι ι ℂ | X.PosSemidef} := by
  intro X hX Y hY s t hs ht _
  exact ((show X.PosSemidef from hX).smul hs).add ((show Y.PosSemidef from hY).smul ht)

lemma s5_integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {r : ℕ}
    (f : Matrix.unitaryGroup (Fin r) ℂ → E) (hf : Continuous f) : Integrable f (haar r) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma s5_exists_effect_linear {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) :
    ∃ T : Matrix ι ι ℂ →ₗ[ℝ] ℝ, ∀ X, T X = (M * X).trace.re :=
  ⟨{ toFun := fun X => (M * X).trace.re
     map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.trace_add]
     map_smul' := fun c X => by simp [Matrix.trace_smul] },
   fun _ => rfl⟩

/-- Concavity of the root fidelity in its first argument under Haar averages (Fuchs–Caves). -/
lemma s5_concavity1 {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (g : Matrix.unitaryGroup (Fin r) ℂ → Matrix ι ι ℂ) (hg : Continuous g)
    (hgs : ∀ U, IsState (g U)) (Y : Matrix ι ι ℂ) (hY : IsState Y) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ U, c ≤ fidelity (g U) Y) : c ≤ fidelity (∫ U, g U ∂haar r) Y := by
  have hg_int := s5_integrable_of_continuous g hg
  have hG : IsState (∫ U, g U ∂haar r) :=
    s5_convex_state.integral_mem s5_isClosed_state (Filter.Eventually.of_forall hgs) hg_int
  obtain ⟨m, M, hM, hMeq⟩ := (MayersBC.fuchs_caves _ _ hG hY).2
  have hbound : ∀ U, Real.sqrt c ≤ ∑ j, Real.sqrt ((M j * g U).trace.re * (M j * Y).trace.re) := by
    intro U
    have h3 : Real.sqrt c ≤ QAlgorithms.rootFidelity (g U) Y :=
      (Real.sqrt_le_sqrt (hc U)).trans_eq (Real.sqrt_sq (s5_rootFidelity_nonneg _ _))
    have h4 := (MayersBC.fuchs_caves _ _ (hgs U) hY).1 M hM
    exact h3.trans h4
  have hp_cont : ∀ j, Continuous fun U => (M j * g U).trace.re := fun j =>
    Complex.continuous_re.comp ((continuous_const.matrix_mul hg).matrix_trace)
  have hint_p : ∀ j, Integrable (fun U => (M j * g U).trace.re * (M j * Y).trace.re) (haar r) :=
    fun j => s5_integrable_of_continuous _ ((hp_cont j).mul continuous_const)
  have hint_h : ∀ j, Integrable (fun U => Real.sqrt ((M j * g U).trace.re * (M j * Y).trace.re))
      (haar r) := fun j =>
    s5_integrable_of_continuous _ (Real.continuous_sqrt.comp ((hp_cont j).mul continuous_const))
  have hp_nonneg : ∀ U j, 0 ≤ (M j * g U).trace.re := fun U j =>
    s5_trace_mul_nonneg _ _ (hM.1 j) (hgs U).1
  have hq_nonneg : ∀ j, 0 ≤ (M j * Y).trace.re := fun j =>
    s5_trace_mul_nonneg _ _ (hM.1 j) hY.1
  have hstep : Real.sqrt c ≤
      ∑ j, ∫ U, Real.sqrt ((M j * g U).trace.re * (M j * Y).trace.re) ∂haar r := by
    rw [← integral_finsetSum _ (fun j _ => hint_h j)]
    have h := integral_mono (integrable_const (Real.sqrt c))
      (integrable_finsetSum _ (fun j _ => hint_h j)) hbound
    have hconst : ∫ _U, Real.sqrt c ∂(haar r) = Real.sqrt c := by simp
    rw [hconst] at h
    exact h
  have hjensen : ∀ j, ∫ U, Real.sqrt ((M j * g U).trace.re * (M j * Y).trace.re) ∂haar r ≤
      Real.sqrt ((M j * ∫ U, g U ∂haar r).trace.re * (M j * Y).trace.re) := by
    intro j
    have h := s5_integral_sqrt_le (haar r) _ (hint_p j)
      (fun U => mul_nonneg (hp_nonneg U j) (hq_nonneg j)) (hint_h j)
    rw [integral_mul_const] at h
    obtain ⟨T, hT⟩ := s5_exists_effect_linear (M j)
    have hTi := s5_map_integral T hg_int
    simp only [hT] at hTi
    rw [hTi]
    exact h
  have hfinal : Real.sqrt c ≤ QAlgorithms.rootFidelity (∫ U, g U ∂haar r) Y := by
    rw [← hMeq]
    exact hstep.trans (Finset.sum_le_sum fun j _ => hjensen j)
  show c ≤ QAlgorithms.rootFidelity (∫ U, g U ∂haar r) Y ^ 2
  calc c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc0).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg c) hfinal 2

/-- Concavity of the squared fidelity in its second argument under Haar averages. -/
lemma s5_concave_int {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} (ρ : Op ι) (hρ : IsState ρ)
    (g : Matrix.unitaryGroup (Fin r) ℂ → Matrix ι ι ℂ) (hg : Continuous g)
    (hgs : ∀ U, IsState (g U)) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ U, c ≤ fidelity ρ (g U)) : c ≤ fidelity ρ (∫ U, g U ∂haar r) := by
  have hG : IsState (∫ U, g U ∂haar r) :=
    s5_convex_state.integral_mem s5_isClosed_state (Filter.Eventually.of_forall hgs)
      (s5_integrable_of_continuous g hg)
  rw [s5_fid_symm ρ _ hρ.1 hG.1]
  refine s5_concavity1 g hg hgs ρ hρ c hc0 fun U => ?_
  rw [s5_fid_symm (g U) ρ (hgs U).1 hρ.1]
  exact hc U

end Fid

/-! ## The unitary twirl -/

section Twirl
open Matrix MeasureTheory
open scoped MatrixOrder Matrix.Norms.Elementwise

instance s5_haar_inv (d : ℕ) : (haar d).IsMulLeftInvariant := by
  unfold haar; infer_instance

lemma s5_cont_tp (d n : ℕ) :
    Continuous (fun U : Matrix.unitaryGroup (Fin d) ℂ => tensorPower n (U : Op (Fin d))) := by
  refine continuous_matrix fun i j => ?_
  change Continuous fun U : Matrix.unitaryGroup (Fin d) ℂ => ∏ t, (U : Op (Fin d)) (i t) (j t)
  exact continuous_finsetProd _ fun t _ => continuous_subtype_val.matrix_elem _ _

lemma s5_U_mul {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Op (Fin d))ᴴ * (U : Op (Fin d)) = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp U.2
  rwa [Matrix.star_eq_conjTranspose] at this

lemma s5_U_mul' {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Op (Fin d)) * (U : Op (Fin d))ᴴ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp U.2
  rwa [Matrix.star_eq_conjTranspose] at this

lemma s5_tp_mem {d : ℕ} (n : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPower n (U : Op (Fin d)) ∈ Matrix.unitaryGroup (Word (Fin d) n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact s5_tp_unitary' n _ (s5_U_mul' U)

lemma s5_state_conj {ι : Type} [Fintype ι] [DecidableEq ι] (W Y : Op ι) (hW : Wᴴ * W = 1) (hY : IsState Y) :
    IsState (W * Y * Wᴴ) := by
  refine ⟨hY.1.mul_mul_conjTranspose_same W, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  exact hY.2

lemma s5_tp_state {d : ℕ} (n : ℕ) (ρ : Op (Fin d)) (hρ : IsState ρ) :
    IsState (tensorPower n ρ) := by
  refine ⟨?_, by rw [s5_tp_trace, hρ.2, one_pow]⟩
  have hs : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg ρ)).star_eq
  have hss : CFC.sqrt ρ * CFC.sqrt ρ = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  have : tensorPower n ρ = (tensorPower n (CFC.sqrt ρ))ᴴ * tensorPower n (CFC.sqrt ρ) := by
    rw [s5_tp_conjTranspose, s5_tp_mul, hs, hss]
  rw [this]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma s5_kraus_cont {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ} (E : Fin m → Matrix κ ι ℂ) :
    Continuous (QAlgorithms.krausApply E) := by
  unfold QAlgorithms.krausApply
  exact continuous_finsetSum _ fun j _ =>
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

lemma s5_twirl_isChannel {d : ℕ} {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]
    [DecidableEq ι] [DecidableEq κ]
    (A : J → Matrix.unitaryGroup (Fin d) ℂ → Matrix κ ι ℂ) (hA : ∀ j, Continuous (A j))
    (hTP : ∀ U, ∑ j, (A j U)ᴴ * A j U = 1) :
    QAlgorithms.IsChannel (fun X : Matrix ι ι ℂ => ∫ U, ∑ j, A j U * X * (A j U)ᴴ ∂haar d) := by
  set Gi : Matrix.unitaryGroup (Fin d) ℂ → Matrix (κ × ι) (κ × ι) ℂ := fun U =>
    ∑ j, Matrix.vecMulVec (fun p : κ × ι => A j U p.1 p.2)
      (star (fun p : κ × ι => A j U p.1 p.2)) with hGi
  have hGi_cont : Continuous Gi := by
    refine continuous_finsetSum _ fun j _ => ?_
    refine continuous_matrix fun x y => ?_
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    exact ((hA j).matrix_elem x.1 x.2).mul ((hA j).matrix_elem y.1 y.2).star
  have hGi_psd : ∀ U, (Gi U).PosSemidef := fun U =>
    Matrix.posSemidef_sum _ fun j _ => Matrix.posSemidef_vecMulVec_self_star _
  have hG : (∫ U, Gi U ∂haar d).PosSemidef :=
    s5_convex_psd.integral_mem s5_isClosed_psd (Filter.Eventually.of_forall hGi_psd)
      (s5_integrable_of_continuous Gi hGi_cont)
  obtain ⟨F, hF⟩ := s5_kraus_of_psd _ hG
  have hcontX : ∀ X : Matrix ι ι ℂ, Continuous fun U => ∑ j, A j U * X * (A j U)ᴴ := fun X =>
    continuous_finsetSum _ fun j _ =>
      ((hA j).matrix_mul continuous_const).matrix_mul (hA j).matrix_conjTranspose
  have hΦ : ∀ X : Matrix ι ι ℂ,
      (∫ U, ∑ j, A j U * X * (A j U)ᴴ ∂haar d) = ∑ k, F k * X * (F k)ᴴ := by
    intro X
    let L : Matrix (κ × ι) (κ × ι) ℂ →ₗ[ℝ] Matrix κ κ ℂ :=
      { toFun := fun H => Matrix.of fun a b => ∑ c, ∑ e, X c e * H (a, c) (b, e)
        map_add' := by
          intro H H'
          ext a b
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro r H
          ext a b
          simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
          rw [mul_smul_comm] }
    have hpt : ∀ U, ∑ j, A j U * X * (A j U)ᴴ = L (Gi U) := by
      intro U
      ext a b
      have e1 : ∀ j, (A j U * X * (A j U)ᴴ) a b =
          ∑ c, ∑ e, X c e * (A j U a c * star (A j U b e)) := by
        intro j
        simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      rw [Matrix.sum_apply]
      simp only [e1]
      show _ = ∑ c, ∑ e, X c e * Gi U (a, c) (b, e)
      simp only [hGi, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      exact Finset.sum_comm
    rw [← hF X]
    calc (∫ U, ∑ j, A j U * X * (A j U)ᴴ ∂haar d) = ∫ U, L (Gi U) ∂haar d := by
          congr 1
          funext U
          exact hpt U
      _ = L (∫ U, Gi U ∂haar d) :=
          (s5_map_integral L (s5_integrable_of_continuous Gi hGi_cont)).symm
      _ = _ := rfl
  refine s5_isChannel_of _ F ?_ hΦ
  apply s5_kraus_tp_of_trace
  intro X
  rw [← hΦ X]
  have htr := s5_map_integral (Matrix.traceLinearMap κ ℝ ℂ)
    (s5_integrable_of_continuous _ (hcontX X))
  simp only [Matrix.traceLinearMap_apply] at htr
  rw [htr]
  have hpt2 : ∀ U, (∑ j, A j U * X * (A j U)ᴴ).trace = X.trace := by
    intro U
    rw [Matrix.trace_sum]
    have : ∀ j, (A j U * X * (A j U)ᴴ).trace = ((A j U)ᴴ * A j U * X).trace := by
      intro j
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [this]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hTP U, Matrix.one_mul]
  simp only [hpt2]
  simp

/-- The unitary twirl `T̄(X) = ∫ U^{⊗(N+M)} T(U^{†⊗N} X U^{⊗N}) U^{†⊗(N+M)} dU`. -/
def s5_Tu (d N M : ℕ) (T : Cloner d N (N + M)) : Cloner d N (N + M) := fun X =>
  ∫ U, tensorPower (N + M) (U : Op (Fin d)) *
    T ((tensorPower N (U : Op (Fin d)))ᴴ * X * tensorPower N (U : Op (Fin d))) *
    (tensorPower (N + M) (U : Op (Fin d)))ᴴ ∂haar d

lemma s5_Tu_isChannel (d N M : ℕ) (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T) :
    QAlgorithms.IsChannel (s5_Tu d N M T) := by
  obtain ⟨k, E, hE, hTE⟩ := hT
  unfold QAlgorithms.IsKrausFamily at hE
  have hfun : s5_Tu d N M T = fun X => ∫ U, ∑ j,
      (tensorPower (N + M) (U : Op (Fin d)) * E j * (tensorPower N (U : Op (Fin d)))ᴴ) * X *
      (tensorPower (N + M) (U : Op (Fin d)) * E j * (tensorPower N (U : Op (Fin d)))ᴴ)ᴴ ∂haar d := by
    funext X
    unfold s5_Tu
    congr 1
    funext U
    rw [hTE]
    unfold QAlgorithms.krausApply
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hfun]
  apply s5_twirl_isChannel
  · intro j
    exact ((s5_cont_tp d (N + M)).matrix_mul continuous_const).matrix_mul
      (s5_cont_tp d N).matrix_conjTranspose
  · intro U
    have h1 := s5_tp_unitary (N + M) _ (s5_U_mul U)
    have h2 := s5_tp_unitary' N _ (s5_U_mul' U)
    have : ∀ j, (tensorPower (N + M) (U : Op (Fin d)) * E j * (tensorPower N (U : Op (Fin d)))ᴴ)ᴴ *
        (tensorPower (N + M) (U : Op (Fin d)) * E j * (tensorPower N (U : Op (Fin d)))ᴴ) =
        tensorPower N (U : Op (Fin d)) * ((E j)ᴴ * E j) * (tensorPower N (U : Op (Fin d)))ᴴ := by
      intro j
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
      calc tensorPower N (U : Op (Fin d)) * ((E j)ᴴ * (tensorPower (N + M) (U : Op (Fin d)))ᴴ) *
            (tensorPower (N + M) (U : Op (Fin d)) * E j * (tensorPower N (U : Op (Fin d)))ᴴ)
          = tensorPower N (U : Op (Fin d)) * ((E j)ᴴ * ((tensorPower (N + M) (U : Op (Fin d)))ᴴ *
              tensorPower (N + M) (U : Op (Fin d))) * E j) * (tensorPower N (U : Op (Fin d)))ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_one]
    simp only [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hE, Matrix.mul_one, h2]

lemma s5_unit_coe_mul {d : ℕ} (V U : Matrix.unitaryGroup (Fin d) ℂ) :
    ((V⁻¹ * U : Matrix.unitaryGroup (Fin d) ℂ) : Op (Fin d)) = (V : Op (Fin d))ᴴ * (U : Op (Fin d)) := by
  rw [Submonoid.coe_mul]
  rfl

lemma s5_alg {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (Tm : Op ι → Op κ) (Wn Un X : Op ι)
    (Wm Um : Op κ) (hWm : Wm * Wmᴴ = 1) :
    Um * Tm (Unᴴ * (Wn * X * Wnᴴ) * Un) * Umᴴ =
      Wm * ((Wmᴴ * Um) * Tm ((Wnᴴ * Un)ᴴ * X * (Wnᴴ * Un)) * (Wmᴴ * Um)ᴴ) * Wmᴴ := by
  have harg : (Wnᴴ * Un)ᴴ * X * (Wnᴴ * Un) = Unᴴ * (Wn * X * Wnᴴ) * Un := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [harg]
  generalize Tm (Unᴴ * (Wn * X * Wnᴴ) * Un) = Y
  rw [conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [hWm, Matrix.mul_one, ← Matrix.mul_assoc Wm Wmᴴ, hWm, Matrix.one_mul]

lemma s5_Tu_cov (d N M : ℕ) (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T)
    (V : Matrix.unitaryGroup (Fin d) ℂ) (X : Op (Word (Fin d) N)) :
    s5_Tu d N M T (tensorPower N (V : Op (Fin d)) * X * (tensorPower N (V : Op (Fin d)))ᴴ) =
      tensorPower (N + M) (V : Op (Fin d)) * s5_Tu d N M T X *
        (tensorPower (N + M) (V : Op (Fin d)))ᴴ := by
  obtain ⟨k, E, hE, hTE⟩ := hT
  have hTc : Continuous T := by
    have : T = QAlgorithms.krausApply E := funext hTE
    rw [this]; exact s5_kraus_cont E
  obtain ⟨f, hf⟩ : ∃ f : Matrix.unitaryGroup (Fin d) ℂ → Op (Word (Fin d) (N + M)),
      ∀ U, f U = tensorPower (N + M) (U : Op (Fin d)) *
        T ((tensorPower N (U : Op (Fin d)))ᴴ * X * tensorPower N (U : Op (Fin d))) *
        (tensorPower (N + M) (U : Op (Fin d)))ᴴ := ⟨_, fun _ => rfl⟩
  have hfc : Continuous f := by
    rw [show f = fun U : Matrix.unitaryGroup (Fin d) ℂ => tensorPower (N + M) (U : Op (Fin d)) *
        T ((tensorPower N (U : Op (Fin d)))ᴴ * X * tensorPower N (U : Op (Fin d))) *
        (tensorPower (N + M) (U : Op (Fin d)))ᴴ from funext hf]
    exact ((s5_cont_tp d (N + M)).matrix_mul (hTc.comp
      (((s5_cont_tp d N).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        (s5_cont_tp d N)))).matrix_mul (s5_cont_tp d (N + M)).matrix_conjTranspose
  obtain ⟨Wm, hWm⟩ : ∃ Wm, Wm = tensorPower (N + M) (V : Op (Fin d)) := ⟨_, rfl⟩
  let L : Op (Word (Fin d) (N + M)) →ₗ[ℝ] Op (Word (Fin d) (N + M)) :=
    { toFun := fun Y => Wm * Y * Wmᴴ
      map_add' := fun Y Z => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun r Y => by simp }
  have hWW : Wm * Wmᴴ = 1 := by rw [hWm]; exact s5_tp_unitary' (N + M) _ (s5_U_mul' V)
  have hpt : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      tensorPower (N + M) (U : Op (Fin d)) *
        T ((tensorPower N (U : Op (Fin d)))ᴴ *
          (tensorPower N (V : Op (Fin d)) * X * (tensorPower N (V : Op (Fin d)))ᴴ) *
          tensorPower N (U : Op (Fin d))) * (tensorPower (N + M) (U : Op (Fin d)))ᴴ =
      L (f (V⁻¹ * U)) := by
    intro U
    show _ = Wm * f (V⁻¹ * U) * Wmᴴ
    rw [hf, s5_unit_coe_mul, ← s5_tp_mul, ← s5_tp_mul]
    rw [← s5_tp_conjTranspose N (V : Op (Fin d)), ← s5_tp_conjTranspose (N + M) (V : Op (Fin d)),
      ← hWm]
    exact s5_alg T _ _ X Wm _ hWW
  have hint := s5_integrable_of_continuous (fun U => f (V⁻¹ * U))
    (hfc.comp (continuous_const.mul continuous_id))
  have hTu : ∀ Y, s5_Tu d N M T Y = ∫ U, tensorPower (N + M) (U : Op (Fin d)) *
      T ((tensorPower N (U : Op (Fin d)))ᴴ * Y * tensorPower N (U : Op (Fin d))) *
      (tensorPower (N + M) (U : Op (Fin d)))ᴴ ∂haar d := fun Y => rfl
  rw [hTu, hTu]
  calc (∫ U, tensorPower (N + M) (U : Op (Fin d)) *
        T ((tensorPower N (U : Op (Fin d)))ᴴ *
          (tensorPower N (V : Op (Fin d)) * X * (tensorPower N (V : Op (Fin d)))ᴴ) *
          tensorPower N (U : Op (Fin d))) * (tensorPower (N + M) (U : Op (Fin d)))ᴴ ∂haar d)
      = ∫ U, L (f (V⁻¹ * U)) ∂haar d := by
        congr 1
        funext U
        exact hpt U
    _ = L (∫ U, f (V⁻¹ * U) ∂haar d) := (s5_map_integral L hint).symm
    _ = L (∫ U, f U ∂haar d) := by rw [integral_mul_left_eq_self f V⁻¹]
    _ = Wm * (∫ U, f U ∂haar d) * Wmᴴ := rfl
    _ = _ := by
        rw [hWm]
        congr 2
        congr 1
        funext U
        exact hf U

lemma s5_conj_state {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : Op (Fin d)) (hρ : IsState ρ) :
    IsState ((U : Op (Fin d))ᴴ * ρ * (U : Op (Fin d))) := by
  have h := s5_state_conj ((U : Op (Fin d))ᴴ) ρ (by rw [conjTranspose_conjTranspose]; exact s5_U_mul' U) hρ
  rwa [conjTranspose_conjTranspose] at h

lemma s5_Tu_fid (d N M : ℕ) (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T) (r : ℕ)
    (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ ρ : Op (Fin d), IsState ρ → ρ.rank ≤ r →
      c ≤ fidelity (tensorPower (N + M) ρ) (T (tensorPower N ρ)))
    (ρ : Op (Fin d)) (hρ : IsState ρ) (hr : ρ.rank ≤ r) :
    c ≤ fidelity (tensorPower (N + M) ρ) (s5_Tu d N M T (tensorPower N ρ)) := by
  have hTc : Continuous T := by
    obtain ⟨k, E, hE, hTE⟩ := hT
    have : T = QAlgorithms.krausApply E := funext hTE
    rw [this]; exact s5_kraus_cont E
  obtain ⟨g, hg⟩ : ∃ g : Matrix.unitaryGroup (Fin d) ℂ → Op (Word (Fin d) (N + M)),
      ∀ U, g U = tensorPower (N + M) (U : Op (Fin d)) *
        T ((tensorPower N (U : Op (Fin d)))ᴴ * tensorPower N ρ * tensorPower N (U : Op (Fin d))) *
        (tensorPower (N + M) (U : Op (Fin d)))ᴴ := ⟨_, fun _ => rfl⟩
  have hTu : s5_Tu d N M T (tensorPower N ρ) = ∫ U, g U ∂haar d := by
    unfold s5_Tu
    congr 1
    funext U
    exact (hg U).symm
  rw [hTu]
  have hgc : Continuous g := by
    rw [show g = fun U : Matrix.unitaryGroup (Fin d) ℂ => tensorPower (N + M) (U : Op (Fin d)) *
        T ((tensorPower N (U : Op (Fin d)))ᴴ * tensorPower N ρ * tensorPower N (U : Op (Fin d))) *
        (tensorPower (N + M) (U : Op (Fin d)))ᴴ from funext hg]
    exact ((s5_cont_tp d (N + M)).matrix_mul (hTc.comp
      (((s5_cont_tp d N).matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
        (s5_cont_tp d N)))).matrix_mul (s5_cont_tp d (N + M)).matrix_conjTranspose
  have hrank : ∀ U : Matrix.unitaryGroup (Fin d) ℂ,
      ((U : Op (Fin d))ᴴ * ρ * (U : Op (Fin d))).rank ≤ r := fun U =>
    ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans hr
  have hgU : ∀ U : Matrix.unitaryGroup (Fin d) ℂ, g U = tensorPower (N + M) (U : Op (Fin d)) *
      T (tensorPower N ((U : Op (Fin d))ᴴ * ρ * (U : Op (Fin d)))) *
      (tensorPower (N + M) (U : Op (Fin d)))ᴴ := by
    intro U
    rw [hg, ← s5_tp_mul, ← s5_tp_mul, s5_tp_conjTranspose]
  have hgs : ∀ U, IsState (g U) := fun U => by
    rw [hgU]
    exact s5_state_conj _ _ (s5_tp_unitary _ _ (s5_U_mul U))
      (s5_channel_state T hT _ (s5_tp_state N _ (s5_conj_state U ρ hρ)))
  refine s5_concave_int (tensorPower (N + M) ρ) (s5_tp_state _ ρ hρ) g hgc hgs c hc0 fun U => ?_
  have hρeq : tensorPower (N + M) ρ = tensorPower (N + M) (U : Op (Fin d)) *
      tensorPower (N + M) ((U : Op (Fin d))ᴴ * ρ * (U : Op (Fin d))) *
      (tensorPower (N + M) (U : Op (Fin d)))ᴴ := by
    rw [← s5_tp_conj]
    congr 1
    calc ρ = ((U : Op (Fin d)) * (U : Op (Fin d))ᴴ) * ρ * ((U : Op (Fin d)) * (U : Op (Fin d))ᴴ) := by
          rw [s5_U_mul', Matrix.one_mul, Matrix.mul_one]
      _ = (U : Op (Fin d)) * ((U : Op (Fin d))ᴴ * ρ * (U : Op (Fin d))) * (U : Op (Fin d))ᴴ := by
          simp only [Matrix.mul_assoc]
  rw [hρeq, hgU, s5_fid_unitary _ _ (s5_tp_state _ _ (s5_conj_state U ρ hρ)).1
    (s5_channel_state T hT _ (s5_tp_state N _ (s5_conj_state U ρ hρ))).1 _ (s5_tp_mem _ U)]
  exact hc _ (s5_conj_state U ρ hρ) (hrank U)

end Twirl

/-! ## Permutation symmetrization and the main statement -/

section Final
open Matrix

/-- The uniform weight on `S_{N+M} × S_N`. -/
def s5_w (N M : ℕ) : ℝ :=
  1 / ((Fintype.card (Equiv.Perm (Fin (N + M))) : ℝ) * (Fintype.card (Equiv.Perm (Fin N)) : ℝ))

/-- `T̄(X) = avg_{π,σ} P_π T_U(P_σ X P_σ†) P_π†` with `T_U` the unitary twirl of `T`. -/
def s5_Tbar (d N M : ℕ) (T : Cloner d N (N + M)) : Cloner d N (N + M) := fun X =>
  ∑ q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N),
    (((fun _ : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N) => s5_w N M) q : ℝ) : ℂ) •
      ((fun q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N) =>
          permMatrix (a := Fin d) (N + M) q.1) q *
        s5_Tu d N M T ((fun q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N) =>
          permMatrix (a := Fin d) N q.2) q * X *
          ((fun q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N) =>
            permMatrix (a := Fin d) N q.2) q)ᴴ) *
        ((fun q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N) =>
          permMatrix (a := Fin d) (N + M) q.1) q)ᴴ)

lemma s5_w_nonneg (N M : ℕ) : 0 ≤ s5_w N M := by
  unfold s5_w; positivity

lemma s5_w_sum (N M : ℕ) :
    ∑ _q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N), s5_w N M = 1 := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, s5_w]
  have h1 : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (N + M))) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h2 : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

lemma s5_Tbar_isChannel (d N M : ℕ) (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T) :
    QAlgorithms.IsChannel (s5_Tbar d N M T) :=
  s5_mixture (s5_Tu d N M T) (s5_Tu_isChannel d N M T hT) (fun _ => s5_w N M)
    (fun _ => s5_w_nonneg N M) (s5_w_sum N M) (fun q => permMatrix (a := Fin d) (N + M) q.1)
    (fun q => permMatrix (a := Fin d) N q.2) (fun q => s5_pm_unitary _ _) (fun q => s5_pm_unitary _ _)

lemma s5_Tbar_cov (d N M : ℕ) (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T) :
    UnitaryCovariant (s5_Tbar d N M T) := by
  intro U X
  unfold s5_Tbar
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hV := s5_pm_comm_tp (a := Fin d) N q.2 (U : Op (Fin d))
  have hW := s5_pm_comm_tp (a := Fin d) (N + M) q.1 (U : Op (Fin d))
  have h1 : permMatrix (a := Fin d) N q.2 *
      (tensorPower N (U : Op (Fin d)) * X * (tensorPower N (U : Op (Fin d)))ᴴ) *
      (permMatrix (a := Fin d) N q.2)ᴴ =
      tensorPower N (U : Op (Fin d)) * (permMatrix (a := Fin d) N q.2 * X *
        (permMatrix (a := Fin d) N q.2)ᴴ) * (tensorPower N (U : Op (Fin d)))ᴴ := by
    have h2 : (tensorPower N (U : Op (Fin d)))ᴴ * (permMatrix (a := Fin d) N q.2)ᴴ =
        (permMatrix (a := Fin d) N q.2)ᴴ * (tensorPower N (U : Op (Fin d)))ᴴ := by
      rw [← conjTranspose_mul, ← conjTranspose_mul, hV]
    calc permMatrix (a := Fin d) N q.2 *
          (tensorPower N (U : Op (Fin d)) * X * (tensorPower N (U : Op (Fin d)))ᴴ) *
          (permMatrix (a := Fin d) N q.2)ᴴ
        = (permMatrix (a := Fin d) N q.2 * tensorPower N (U : Op (Fin d))) * X *
          ((tensorPower N (U : Op (Fin d)))ᴴ * (permMatrix (a := Fin d) N q.2)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV, h2]; simp only [Matrix.mul_assoc]
  show permMatrix (a := Fin d) (N + M) q.1 *
      s5_Tu d N M T (permMatrix (a := Fin d) N q.2 *
        (tensorPower N (U : Op (Fin d)) * X * (tensorPower N (U : Op (Fin d)))ᴴ) *
        (permMatrix (a := Fin d) N q.2)ᴴ) * (permMatrix (a := Fin d) (N + M) q.1)ᴴ =
    tensorPower (N + M) (U : Op (Fin d)) * (permMatrix (a := Fin d) (N + M) q.1 *
      s5_Tu d N M T (permMatrix (a := Fin d) N q.2 * X * (permMatrix (a := Fin d) N q.2)ᴴ) *
      (permMatrix (a := Fin d) (N + M) q.1)ᴴ) * (tensorPower (N + M) (U : Op (Fin d)))ᴴ
  rw [h1, s5_Tu_cov d N M T hT U]
  have h3 : (tensorPower (N + M) (U : Op (Fin d)))ᴴ * (permMatrix (a := Fin d) (N + M) q.1)ᴴ =
      (permMatrix (a := Fin d) (N + M) q.1)ᴴ * (tensorPower (N + M) (U : Op (Fin d)))ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, hW]
  calc permMatrix (a := Fin d) (N + M) q.1 *
        (tensorPower (N + M) (U : Op (Fin d)) *
          s5_Tu d N M T (permMatrix (a := Fin d) N q.2 * X * (permMatrix (a := Fin d) N q.2)ᴴ) *
          (tensorPower (N + M) (U : Op (Fin d)))ᴴ) * (permMatrix (a := Fin d) (N + M) q.1)ᴴ
      = (permMatrix (a := Fin d) (N + M) q.1 * tensorPower (N + M) (U : Op (Fin d))) *
          s5_Tu d N M T (permMatrix (a := Fin d) N q.2 * X * (permMatrix (a := Fin d) N q.2)ᴴ) *
          ((tensorPower (N + M) (U : Op (Fin d)))ᴴ * (permMatrix (a := Fin d) (N + M) q.1)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, h3]; simp only [Matrix.mul_assoc]

lemma s5_Tbar_perm (d N M : ℕ) (T : Cloner d N (N + M)) :
    PermInvariant d N (N + M) (s5_Tbar d N M T) := by
  intro π σ X
  show permMatrix (a := Fin d) (N + M) π *
      s5_Tbar d N M T (permMatrix (a := Fin d) N σ * X * (permMatrix (a := Fin d) N σ)ᴴ) *
      (permMatrix (a := Fin d) (N + M) π)ᴴ = s5_Tbar d N M T X
  unfold s5_Tbar
  rw [Finset.mul_sum, Finset.sum_mul]
  have hterm : ∀ q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N),
      permMatrix (a := Fin d) (N + M) π * ((s5_w N M : ℂ) •
        (permMatrix (a := Fin d) (N + M) q.1 *
          s5_Tu d N M T (permMatrix (a := Fin d) N q.2 *
            (permMatrix (a := Fin d) N σ * X * (permMatrix (a := Fin d) N σ)ᴴ) *
            (permMatrix (a := Fin d) N q.2)ᴴ) * (permMatrix (a := Fin d) (N + M) q.1)ᴴ)) *
        (permMatrix (a := Fin d) (N + M) π)ᴴ =
      (s5_w N M : ℂ) • (permMatrix (a := Fin d) (N + M) (π * q.1) *
        s5_Tu d N M T (permMatrix (a := Fin d) N (q.2 * σ) * X *
          (permMatrix (a := Fin d) N (q.2 * σ))ᴴ) * (permMatrix (a := Fin d) (N + M) (π * q.1))ᴴ) := by
    intro q
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [← s5_pm_mul, ← s5_pm_mul, conjTranspose_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp only [hterm]
  exact Fintype.sum_equiv ((Equiv.mulLeft π).prodCongr (Equiv.mulRight σ)) _ _ (fun q => rfl)

lemma s5_Tbar_apply (d N M : ℕ) (T : Cloner d N (N + M)) (ρ : Op (Fin d)) :
    s5_Tbar d N M T (tensorPower N ρ) =
      ∑ q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N), ((s5_w N M : ℝ) : ℂ) •
        (permMatrix (a := Fin d) (N + M) q.1 * s5_Tu d N M T (tensorPower N ρ) *
          (permMatrix (a := Fin d) (N + M) q.1)ᴴ) := by
  unfold s5_Tbar
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only
  rw [s5_pm_tp_conj]

lemma s5_Tbar_fid (d N M : ℕ) (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T) (r : ℕ)
    (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ ρ : Op (Fin d), IsState ρ → ρ.rank ≤ r →
      c ≤ fidelity (tensorPower (N + M) ρ) (T (tensorPower N ρ)))
    (ρ : Op (Fin d)) (hρ : IsState ρ) (hr : ρ.rank ≤ r) :
    c ≤ fidelity (tensorPower (N + M) ρ) (s5_Tbar d N M T (tensorPower N ρ)) := by
  rw [s5_Tbar_apply]
  have hYc := s5_Tu_fid d N M T hT r c hc0 hc ρ hρ hr
  have hY := s5_channel_state _ (s5_Tu_isChannel d N M T hT) _ (s5_tp_state N ρ hρ)
  generalize s5_Tu d N M T (tensorPower N ρ) = Y at hY hYc ⊢
  have hR := s5_tp_state (N + M) ρ hρ
  have hPR : ∀ q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N),
      permMatrix (a := Fin d) (N + M) q.1 * tensorPower (N + M) ρ *
        (permMatrix (a := Fin d) (N + M) q.1)ᴴ = tensorPower (N + M) ρ :=
    fun q => s5_pm_tp_conj (N + M) q.1 ρ
  generalize tensorPower (N + M) ρ = R at hR hYc hPR ⊢
  refine s5_concave_fin R hR
    (fun q : Equiv.Perm (Fin (N + M)) × Equiv.Perm (Fin N) =>
      permMatrix (a := Fin d) (N + M) q.1 * Y * (permMatrix (a := Fin d) (N + M) q.1)ᴴ)
    (fun q => s5_state_conj _ _ (s5_pm_unitary _ _) hY) (fun _ => s5_w N M)
    (fun _ => s5_w_nonneg N M) (s5_w_sum N M) c hc0 fun q => ?_
  have hmem : permMatrix (a := Fin d) (N + M) q.1 ∈
      Matrix.unitaryGroup (Word (Fin d) (N + M)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact s5_pm_unitary' _ _
  calc c ≤ fidelity R Y := hYc
    _ = fidelity (permMatrix (a := Fin d) (N + M) q.1 * R * (permMatrix (a := Fin d) (N + M) q.1)ᴴ)
          (permMatrix (a := Fin d) (N + M) q.1 * Y * (permMatrix (a := Fin d) (N + M) q.1)ᴴ) :=
        (s5_fid_unitary _ _ hR.1 hY.1 _ hmem).symm
    _ = _ := by rw [hPR q]

end Final

theorem solution (d N M : ℕ) (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T) :
    ∃ T' : Cloner d N (N + M), QAlgorithms.IsChannel T' ∧ UnitaryCovariant T' ∧
      PermInvariant d N (N + M) T' ∧
      ∀ (r : ℕ) (c : ℝ),
        (∀ ρ : Op (Fin d), IsState ρ → ρ.rank ≤ r →
          c ≤ fidelity (tensorPower (N + M) ρ) (T (tensorPower N ρ))) →
        ∀ ρ : Op (Fin d), IsState ρ → ρ.rank ≤ r →
          c ≤ fidelity (tensorPower (N + M) ρ) (T' (tensorPower N ρ)) := by
  refine ⟨s5_Tbar d N M T, s5_Tbar_isChannel d N M T hT, s5_Tbar_cov d N M T hT,
    s5_Tbar_perm d N M T, ?_⟩
  intro r c hc ρ hρ hr
  rcases lt_or_ge c 0 with hc0 | hc0
  · exact hc0.le.trans (s5_fid_nonneg _ _)
  · exact s5_Tbar_fid d N M T hT r c hc0 hc ρ hρ hr
