-- Prove2me | solution 1 for ThermalShadow.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:29:08.28702+00:00
-- url     : https://prove2.me/submissions/30523129-d5c8-45c4-ad8b-0c45e44febb6

import Mathlib
import Definitions.hex_24.hex_61.Def_ThermalShadow_PhaseQuery
import Theorems.hex_56.hex_42.Thm_ThermalShadow_lemma_5
import Theorems.hex_41.hex_86.Thm_ThermalShadow_lemma_7
import Theorems.hex_42.hex_b9.Thm_ThermalShadow_corollary_3

open Matrix ThermalShadow
open scoped ComplexOrder

namespace T2aux

section vec

variable {ι : Type*} [Fintype ι]

noncomputable def vn (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

lemma vn_eq (v : ι → ℂ) : vn v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  rw [EuclideanSpace.norm_eq]
  rfl

lemma vn_nonneg (v : ι → ℂ) : 0 ≤ vn v := Real.sqrt_nonneg _

lemma vn_sq (v : ι → ℂ) : vn v ^ 2 = ∑ i, ‖v i‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)

lemma vn_sq_eq_re (v : ι → ℂ) : vn v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vn_sq]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.conj_mul']
  norm_cast

lemma cs (u v : ι → ℂ) : ‖star u ⬝ᵥ v‖ ≤ vn u * vn v := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 u : EuclideanSpace ℂ ι)
    (WithLp.toLp 2 v : EuclideanSpace ℂ ι)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [vn_eq, vn_eq, dotProduct_comm]
  exact h

variable [DecidableEq ι]

/-- A diagonal sum is bounded by the trace norm. -/
lemma diag_le_traceNorm (X : Matrix ι ι ℂ) (G : Finset ι) :
    ∑ x ∈ G, (X x x).re ≤ traceNorm X := by
  set hM := Matrix.isHermitian_conjTranspose_mul_self X with hhM
  set e := hM.eigenvalues with he
  have he0 : ∀ i, 0 ≤ e i := fun i => (Matrix.posSemidef_conjTranspose_mul_self X).eigenvalues_nonneg i
  set b := hM.eigenvectorBasis with hb
  set w : ι → ι → ℂ := fun i => ⇑(b i) with hw
  have hwe : ∀ i, (Xᴴ * X) *ᵥ w i = (e i : ℂ) • w i := by
    intro i
    have := hM.mulVec_eigenvectorBasis i
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at this
    exact this
  have hworth : ∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j
    have h := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  have hXX : ∀ i, star (X *ᵥ w i) ⬝ᵥ (X *ᵥ w i) = (e i : ℂ) := by
    intro i
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
      hwe i, dotProduct_smul, hworth, smul_eq_mul]
    simp
  have hvnX : ∀ i, vn (X *ᵥ w i) = Real.sqrt (e i) := by
    intro i
    rw [← Real.sqrt_sq (vn_nonneg _), vn_sq_eq_re, hXX]
    simp
  have hvnw : ∀ i, vn (w i) = 1 := by
    intro i
    rw [← Real.sqrt_sq (vn_nonneg _), vn_sq_eq_re, hworth]
    simp
  -- the indicator projection
  set P : (ι → ℂ) → (ι → ℂ) := fun v x => if x ∈ G then v x else 0 with hP
  have hPvn : ∀ v, vn (P v) ≤ vn v := by
    intro v
    unfold vn
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro x _
    simp only [hP]
    split_ifs <;> simp
  have hPdot : ∀ u v : ι → ℂ, ∑ x ∈ G, star (u x) * v x = star (P u) ⬝ᵥ v := by
    intro u v
    simp only [dotProduct, hP, Pi.star_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ G)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x => x ∉ G),
        star (if x ∈ G then u x else 0) * v x = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      simp only [Finset.mem_filter] at hx
      simp [hx.2]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro x hx
    simp [hx]
  -- trace in the orthonormal eigenbasis
  set U : Matrix ι ι ℂ := (hM.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUw : ∀ i j, U j i = w i j := by
    intro i j
    rw [hU, IsHermitian.eigenvectorUnitary_apply]
  have hUU : U * star U = 1 := by
    have := (hM.eigenvectorUnitary).2
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have htrace : ∑ x ∈ G, X x x = ∑ i, ∑ x ∈ G, star (w i x) * (X *ᵥ w i) x := by
    -- Σ_{x∈G} X x x = Σ_{x ∈ G} Σ_k X x k (U Uᴴ) k x
    have h1 : ∀ x k : ι, (1 : Matrix ι ι ℂ) k x = ∑ i, w i k * star (w i x) := by
      intro x k
      rw [← hUU]
      simp only [Matrix.mul_apply, Matrix.star_apply, hUw]
    calc ∑ x ∈ G, X x x = ∑ x ∈ G, ∑ k, X x k * (1 : Matrix ι ι ℂ) k x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_eq_single x]
          · simp
          · intro k _ hk; simp [Matrix.one_apply, hk]
          · simp
      _ = ∑ x ∈ G, ∑ k, X x k * ∑ i, w i k * star (w i x) := by
          simp only [h1]
      _ = ∑ x ∈ G, ∑ k, ∑ i, X x k * (w i k * star (w i x)) := by simp only [Finset.mul_sum]
      _ = ∑ x ∈ G, ∑ i, ∑ k, X x k * (w i k * star (w i x)) := by
          apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
      _ = ∑ i, ∑ x ∈ G, ∑ k, X x k * (w i k * star (w i x)) := Finset.sum_comm
      _ = ∑ i, ∑ x ∈ G, star (w i x) * (X *ᵥ w i) x := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro k _
          ring
  have hterm : ∀ i, (∑ x ∈ G, star (w i x) * (X *ᵥ w i) x).re ≤ Real.sqrt (e i) := by
    intro i
    rw [hPdot]
    calc (star (P (w i)) ⬝ᵥ (X *ᵥ w i)).re ≤ ‖star (P (w i)) ⬝ᵥ (X *ᵥ w i)‖ := Complex.re_le_norm _
      _ ≤ vn (P (w i)) * vn (X *ᵥ w i) := cs _ _
      _ ≤ 1 * Real.sqrt (e i) := by
          rw [hvnX]
          apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
          rw [← hvnw i]; exact hPvn _
      _ = Real.sqrt (e i) := one_mul _
  have hre : ∑ x ∈ G, (X x x).re = (∑ x ∈ G, X x x).re := by rw [Complex.re_sum]
  rw [hre, htrace, Complex.re_sum]
  calc ∑ i, (∑ x ∈ G, star (w i x) * (X *ᵥ w i) x).re ≤ ∑ i, Real.sqrt (e i) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = traceNorm X := rfl

end vec

open scoped Matrix.Norms.L2Operator in
lemma opNorm_diag_le {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℂ)
    (hv : ∀ b, ‖v b‖ ≤ 1) : opNorm (diagonal v) ≤ 1 := by
  unfold opNorm
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr hv

lemma gibbs_diagHam {n : ℕ} (β : ℝ) (f : (Fin n → Bool) → Bool) :
    gibbs β (diagHam f) = diagonal (fun b => ((boolGibbs β f b : ℝ) : ℂ)) := by
  have h1 : (-(β:ℂ)) • diagHam f = diagonal (fun b => ((-β * bitVal (f b) : ℝ) : ℂ)) := by
    unfold diagHam bitVal
    rw [← diagonal_smul]
    congr 1
    funext b
    cases h : f b <;> simp [h]
  have h2 : mexp ((-(β:ℂ)) • diagHam f) =
      diagonal (fun b => ((Real.exp (-β * bitVal (f b)) : ℝ) : ℂ)) := by
    unfold mexp
    rw [h1, Matrix.exp_diagonal]
    congr 1
    funext b
    rw [Pi.exp_def, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  unfold gibbs
  rw [h2, trace_diagonal, ← diagonal_smul]
  congr 1
  funext b
  unfold boolGibbs
  push_cast
  rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

lemma expect_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d o : ι → ℂ) :
    expect (diagonal d) (diagonal o) = ∑ b, (d b * o b).re := by
  unfold expect
  rw [diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]

section query

variable {B W : Type*} [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]

lemma exp_unit (x : ℝ) : Complex.exp (Real.pi * Complex.I * (x : ℂ)) *
    star (Complex.exp (Real.pi * Complex.I * (x : ℂ))) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have : Real.pi * Complex.I * (x : ℂ) = ((Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma ctrl_unitary (f : B → ℝ) : ctrlPhase (W := W) f ∈ Matrix.unitaryGroup (Bool × B × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  unfold ctrlPhase
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs
  · exact exp_unit _
  · simp

noncomputable def Pg (g : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ) (t : ℕ) :
    Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  ((List.range t).map g).reverse.prod

lemma Pg_zero (g : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ) : Pg g 0 = 1 := by
  simp [Pg]

lemma Pg_succ (g : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ) (t : ℕ) :
    Pg g (t + 1) = g t * Pg g t := by
  simp [Pg, List.range_succ, List.reverse_append]

lemma Pg_unitary (g : ℕ → Matrix (Bool × B × W) (Bool × B × W) ℂ)
    (hg : ∀ s, g s ∈ Matrix.unitaryGroup (Bool × B × W) ℂ) (t : ℕ) :
    Pg g t ∈ Matrix.unitaryGroup (Bool × B × W) ℂ := by
  induction t with
  | zero => rw [Pg_zero]; exact Submonoid.one_mem _
  | succ t ih => rw [Pg_succ]; exact Submonoid.mul_mem _ (hg t) ih

noncomputable def Uq {T : ℕ} (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ) (j : ℕ) :
    Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  if h : j < T + 1 then (U ⟨j, h⟩ : Matrix _ _ ℂ) else 1

lemma Uq_unitary {T : ℕ} (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ) (j : ℕ) :
    Uq U j ∈ Matrix.unitaryGroup (Bool × B × W) ℂ := by
  unfold Uq
  split_ifs
  · exact (U _).2
  · exact Submonoid.one_mem _

lemma qU_eq {T : ℕ} (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ) (f : B → ℝ) :
    queryUnitary (fun j => (U j : Matrix _ _ ℂ)) f =
      Pg (fun s => Uq U (s + 1) * ctrlPhase (W := W) f) T * Uq U 0 := by
  unfold queryUnitary Pg
  congr 1
  · congr 2
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hi : i < T := by simpa using h1
      simp only [Uq, dif_pos (show i + 1 < T + 1 by omega)]
      rfl

lemma queryUnitary_mem {T : ℕ} (U : Fin (T + 1) → Matrix.unitaryGroup (Bool × B × W) ℂ)
    (f : B → ℝ) :
    queryUnitary (fun j => (U j : Matrix _ _ ℂ)) f ∈ Matrix.unitaryGroup (Bool × B × W) ℂ := by
  rw [qU_eq]
  exact Submonoid.mul_mem _ (Pg_unitary _ (fun s => Submonoid.mul_mem _ (Uq_unitary U (s+1))
    (ctrl_unitary f)) T) (Uq_unitary U 0)

/-- The initial pure basis state. -/
noncomputable def rho0 (x₀ : Bool × B × W) : Matrix (Bool × B × W) (Bool × B × W) ℂ :=
  diagonal fun z => if z = x₀ then 1 else 0

lemma rho0_density (x₀ : Bool × B × W) : IsDensity (rho0 x₀) := by
  constructor
  · unfold rho0
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    split_ifs <;> simp
  · unfold rho0
    rw [trace_diagonal]
    simp

lemma queryOutput_diag {T : ℕ} (U : Fin (T + 1) → Matrix (Bool × B × W) (Bool × B × W) ℂ)
    (f : B → ℝ) (x₀ x : Bool × B × W) :
    (queryOutput U (rho0 x₀) f x x).re = Complex.normSq (queryUnitary U f x x₀) := by
  unfold queryOutput rho0
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, conjTranspose_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [RCLike.star_def, Complex.mul_conj]
  simp

lemma mixed_diag {T : ℕ} (U : Fin (T + 1) → Matrix (Bool × B × W) (Bool × B × W) ℂ)
    (μ : (B → Bool) → ℝ) (x₀ x : Bool × B × W) :
    (mixedQueryOutput U (rho0 x₀) μ x x).re =
      ∑ f, μ f * Complex.normSq (queryUnitary U (boolPhase f) x x₀) := by
  unfold mixedQueryOutput
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul,
    queryOutput_diag]

end query

lemma col_normSq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Matrix ι ι ℂ)
    (hV : V ∈ Matrix.unitaryGroup ι ℂ) (x₀ : ι) : ∑ x, Complex.normSq (V x x₀) = 1 := by
  have h : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV
  have h2 := congrFun (congrFun h x₀) x₀
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 : ∀ x, ((Complex.normSq (V x x₀) : ℝ) : ℂ) = Vᴴ x₀ x * V x x₀ := by
    intro x
    rw [conjTranspose_apply, Complex.normSq_eq_conj_mul_self]
    rfl
  have h4 : ((∑ x, Complex.normSq (V x x₀) : ℝ) : ℂ) = 1 := by
    push_cast
    simp only [h3]
    exact h2
  exact_mod_cast h4

/-- Product (hybrid) bound for i.i.d. transcripts. -/
lemma prod_tv {X : Type*} [Fintype X] (p q : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    ∀ (S : ℕ) (g : (Fin S → X) → ℝ), (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      ∑ y, (∏ s, p (y s)) * g y ≤ ∑ y, (∏ s, q (y s)) * g y + S * ∑ x, |p x - q x| := by
  intro S
  induction S with
  | zero =>
    intro g _ _
    simp
  | succ S ih =>
    intro g hg0 hg1
    have hsplit : ∀ r : X → ℝ, ∑ y : Fin (S+1) → X, (∏ s, r (y s)) * g y =
        ∑ a, r a * ∑ t : Fin S → X, (∏ s, r (t s)) * g (Fin.cons a t) := by
      intro r
      rw [← (Fin.consEquiv (fun _ => X)).sum_comp]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have : (Fin.consEquiv fun _ => X) (a, t) = Fin.cons a t := rfl
      rw [this]
      ring
    rw [hsplit p, hsplit q]
    set h : X → ℝ := fun a => ∑ t : Fin S → X, (∏ s, q (t s)) * g (Fin.cons a t) with hh
    have hstep : ∀ a, ∑ t : Fin S → X, (∏ s, p (t s)) * g (Fin.cons a t) ≤
        h a + S * ∑ x, |p x - q x| :=
      fun a => ih (fun t => g (Fin.cons a t)) (fun t => hg0 _) (fun t => hg1 _)
    have hh0 : ∀ a, 0 ≤ h a := fun a => Finset.sum_nonneg (fun t _ =>
      mul_nonneg (Finset.prod_nonneg (fun s _ => hq _)) (hg0 _))
    have hh1 : ∀ a, h a ≤ 1 := by
      intro a
      calc h a ≤ ∑ t : Fin S → X, (∏ s, q (t s)) * 1 := by
            apply Finset.sum_le_sum; intro t _
            exact mul_le_mul_of_nonneg_left (hg1 _) (Finset.prod_nonneg (fun s _ => hq _))
        _ = ∏ s : Fin S, ∑ x, q x := by
            simp only [mul_one]
            exact (Fintype.prod_sum (fun _ x => q x)).symm
        _ = 1 := by simp [hq1]
    have e1 : ∑ a, p a * ∑ t : Fin S → X, (∏ s, p (t s)) * g (Fin.cons a t) ≤
        ∑ a, p a * (h a + S * ∑ x, |p x - q x|) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (hstep a) (hp a))
    have e2 : ∑ a, p a * (h a + S * ∑ x, |p x - q x|) =
        ∑ a, p a * h a + S * ∑ x, |p x - q x| := by
      rw [Finset.sum_congr rfl (fun a _ => mul_add (p a) (h a) _), Finset.sum_add_distrib,
        ← Finset.sum_mul, hp1, one_mul]
    have e3 : ∑ a, p a * h a ≤ ∑ a, q a * h a + ∑ x, |p x - q x| := by
      rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro a _
      have : p a * h a - q a * h a = (p a - q a) * h a := by ring
      rw [this]
      calc (p a - q a) * h a ≤ |p a - q a| * h a :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hh0 a)
        _ ≤ |p a - q a| * 1 := mul_le_mul_of_nonneg_left (hh1 a) (abs_nonneg _)
        _ = |p a - q a| := mul_one _
    push_cast
    linarith

section post

variable {n m : ℕ}

lemma mem_valid {K : ℕ} {bin : (Fin n → Bool) → Fin m} {cnt : Fin m → ℕ} {I : Finset (Fin n → Bool)} :
    I ∈ validSubsets K bin cnt ↔ I.card = K ∧ ∀ i, (I.filter fun x => bin x = i).card = cnt i := by
  simp [validSubsets]

lemma swap_valid {K : ℕ} {bin : (Fin n → Bool) → Fin m} {cnt : Fin m → ℕ}
    {I : Finset (Fin n → Bool)} (hI : I ∈ validSubsets K bin cnt) {b b' : Fin n → Bool}
    (hb : b ∈ I) (hb' : b' ∉ I) (hbin : bin b' = bin b) :
    insert b' (I.erase b) ∈ validSubsets K bin cnt := by
  rw [mem_valid] at hI ⊢
  obtain ⟨hcard, hcnt⟩ := hI
  have hb'e : b' ∉ I.erase b := fun h => hb' (Finset.mem_of_mem_erase h)
  constructor
  · rw [Finset.card_insert_of_notMem hb'e, Finset.card_erase_of_mem hb]
    have : 1 ≤ I.card := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  · intro i
    rw [Finset.filter_insert, Finset.filter_erase]
    by_cases hi : bin b' = i
    · rw [if_pos hi]
      have hbf : b ∈ I.filter (fun x => bin x = i) := by
        rw [Finset.mem_filter]; exact ⟨hb, by rw [← hbin]; exact hi⟩
      have hb'f : b' ∉ (I.filter (fun x => bin x = i)).erase b :=
        fun h => hb' (Finset.mem_of_mem_filter _ (Finset.mem_of_mem_erase h))
      rw [Finset.card_insert_of_notMem hb'f, Finset.card_erase_of_mem hbf, hcnt i]
      have : 1 ≤ cnt i := by rw [← hcnt i]; exact Finset.card_pos.mpr ⟨b, hbf⟩
      omega
    · rw [if_neg hi]
      have hbf : b ∉ I.filter (fun x => bin x = i) := by
        rw [Finset.mem_filter]; rintro ⟨_, h⟩; exact hi (by rw [hbin]; exact h)
      rw [Finset.erase_eq_of_notMem hbf, hcnt i]

open Classical in
/-- Double counting for the posterior marginal of an unseen point. -/
lemma posterior_marginal (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (D : Finset (Fin n → Bool)) (b : Fin n → Bool) (hb : b ∉ D) :
    ((validSubsets K bin cnt).filter (fun I => D ⊆ I ∧ b ∈ I)).card *
      ((Finset.univ.filter (fun x => bin x = bin b)).card - cnt (bin b)) ≤
    ((validSubsets K bin cnt).filter (fun I => D ⊆ I)).card * cnt (bin b) := by
  set Bl := Finset.univ.filter (fun x => bin x = bin b) with hBl
  set A := (validSubsets K bin cnt).filter (fun I => D ⊆ I ∧ b ∈ I) with hA
  set A' := (validSubsets K bin cnt).filter (fun I => D ⊆ I ∧ b ∉ I) with hA'
  set Z := (validSubsets K bin cnt).filter (fun I => D ⊆ I) with hZ
  have hA'Z : A'.card ≤ Z.card := Finset.card_le_card (fun I hI => by
    simp only [hA', hZ, Finset.mem_filter] at hI ⊢; exact ⟨hI.1, hI.2.1⟩)
  let r : Finset (Fin n → Bool) → Finset (Fin n → Bool) → Prop :=
    fun I J => ∃ b' ∈ Bl, b' ∉ I ∧ J = insert b' (I.erase b)
  have hm : ∀ I ∈ A, Bl.card - cnt (bin b) ≤ (Finset.bipartiteAbove r A' I).card := by
    intro I hI
    simp only [hA, Finset.mem_filter] at hI
    obtain ⟨hIV, hDI, hbI⟩ := hI
    have hIV' := mem_valid.mp hIV
    have hinter : Bl ∩ I = I.filter (fun x => bin x = bin b) := by
      ext x; simp only [hBl, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    have hE : (Bl \ I).card = Bl.card - cnt (bin b) := by
      have := Finset.card_sdiff_add_card_inter Bl I
      rw [hinter, hIV'.2] at this
      omega
    rw [← hE]
    have hinj : Set.InjOn (fun b' => insert b' (I.erase b)) ↑(Bl \ I) := by
      intro x hx y hy hxy
      have hxI : x ∉ I := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)).2
      simp only at hxy
      have h0 : x ∈ insert x (I.erase b) := Finset.mem_insert_self _ _
      rw [hxy] at h0
      rcases Finset.mem_insert.mp h0 with h | h
      · exact h
      · exact absurd (Finset.mem_of_mem_erase h) hxI
    rw [← Finset.card_image_of_injOn hinj]
    apply Finset.card_le_card
    intro J hJ
    rw [Finset.mem_image] at hJ
    obtain ⟨b', hb'E, rfl⟩ := hJ
    rw [Finset.mem_sdiff] at hb'E
    have hb'bin : bin b' = bin b := by
      have := hb'E.1; simp only [hBl, Finset.mem_filter] at this; exact this.2
    unfold Finset.bipartiteAbove
    rw [Finset.mem_filter]
    refine ⟨?_, ⟨b', hb'E.1, hb'E.2, rfl⟩⟩
    simp only [hA', Finset.mem_filter]
    refine ⟨swap_valid hIV hbI hb'E.2 hb'bin, ?_, ?_⟩
    · intro x hx
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_erase]
      exact ⟨fun h => hb (h ▸ hx), hDI hx⟩
    · rw [Finset.mem_insert, Finset.mem_erase]
      push_neg
      exact ⟨fun h => hb'E.2 (h ▸ hbI), fun h => absurd rfl h⟩
  have hn : ∀ J ∈ A', (Finset.bipartiteBelow r A J).card ≤ cnt (bin b) := by
    intro J hJ
    simp only [hA', Finset.mem_filter] at hJ
    have hJV := mem_valid.mp hJ.1
    rw [← hJV.2 (bin b)]
    calc (Finset.bipartiteBelow r A J).card
        ≤ ((J.filter (fun x => bin x = bin b)).image (fun b' => insert b (J.erase b'))).card := by
          apply Finset.card_le_card
          intro I hI
          unfold Finset.bipartiteBelow at hI
          rw [Finset.mem_filter] at hI
          obtain ⟨hIA, b', hb'Bl, hb'I, hJeq⟩ := hI
          simp only [hA, Finset.mem_filter] at hIA
          rw [Finset.mem_image]
          refine ⟨b', ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨by rw [hJeq]; exact Finset.mem_insert_self _ _, ?_⟩
            simp only [hBl, Finset.mem_filter] at hb'Bl; exact hb'Bl.2
          · have hb'e : b' ∉ I.erase b := fun h => hb'I (Finset.mem_of_mem_erase h)
            rw [hJeq, Finset.erase_insert hb'e, Finset.insert_erase hIA.2.2]
      _ ≤ (J.filter (fun x => bin x = bin b)).card := Finset.card_image_le
  have key := Finset.card_mul_le_card_mul r hm hn
  calc A.card * (Bl.card - cnt (bin b)) ≤ A'.card * cnt (bin b) := key
    _ ≤ Z.card * cnt (bin b) := Nat.mul_le_mul_right _ hA'Z

end post

section bins

noncomputable def mkBin (n m : ℕ) (hm : 0 < m) : (Fin n → Bool) → Fin m :=
  fun b => ⟨((Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n)) b).val % m,
    Nat.mod_lt _ hm⟩

lemma mkBin_card (n m : ℕ) (hm : 0 < m) (ℓ : Fin m) :
    (Finset.univ.filter (fun b => mkBin n m hm b = ℓ)).card =
      2 ^ n / m + if ℓ.val < 2 ^ n % m then 1 else 0 := by
  set e := Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Bool) = 2 ^ n) with he
  have h1 : (Finset.univ.filter (fun b => mkBin n m hm b = ℓ)).card =
      ((Finset.range (2 ^ n)).filter (fun x => x % m = ℓ.val)).card := by
    apply Finset.card_bij (fun b _ => (e b).val)
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨(e b).isLt, ?_⟩
      rw [← hb]; rfl
    · intro a _ b _ hab
      exact e.injective (Fin.ext hab)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      refine ⟨e.symm ⟨x, hx.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Fin.ext
        simp only [mkBin]
        rw [← he, Equiv.apply_symm_apply]
        exact hx.2
      · simp
  rw [h1]
  have h2 : ((Finset.range (2 ^ n)).filter (fun x => x % m = ℓ.val)).card =
      Nat.count (fun x => x ≡ ℓ.val [MOD m]) (2 ^ n) := by
    rw [Nat.count_eq_card_filter_range]
    congr 1
    ext x
    simp [Nat.ModEq, Nat.mod_eq_of_lt ℓ.isLt]
  rw [h2, Nat.count_modEq_card _ hm, Nat.mod_eq_of_lt ℓ.isLt]

lemma mkBin_balanced (n m : ℕ) (hm : 0 < m) : IsBalancedBins (mkBin n m hm) := by
  intro i j
  rw [mkBin_card, mkBin_card]
  push_cast
  split_ifs <;> push_cast <;> omega

lemma mkBin_card_ge (n m : ℕ) (hm : 0 < m) (ℓ : Fin m) :
    2 ^ n / m ≤ (Finset.univ.filter (fun b => mkBin n m hm b = ℓ)).card := by
  rw [mkBin_card]; omega

end bins

section tv

lemma tv_of_subsets {m : ℕ} (p q : Fin m → ℝ) (hp : ∑ ℓ, p ℓ = 1) (hq : ∑ ℓ, q ℓ = 1) (η : ℝ)
    (h : ∀ s : Finset (Fin m), ∑ ℓ ∈ s, q ℓ - ∑ ℓ ∈ s, p ℓ ≤ η) : tvDist q p ≤ η := by
  unfold tvDist
  set sp := Finset.univ.filter (fun ℓ => p ℓ ≤ q ℓ) with hsp
  have hsplit : ∀ F : Fin m → ℝ, ∑ ℓ, F ℓ = ∑ ℓ ∈ sp, F ℓ + ∑ ℓ ∈ spᶜ, F ℓ := by
    intro F; rw [Finset.sum_add_sum_compl]
  have h1 : ∑ ℓ, |q ℓ - p ℓ| = ∑ ℓ ∈ sp, (q ℓ - p ℓ) + ∑ ℓ ∈ spᶜ, (p ℓ - q ℓ) := by
    rw [hsplit]
    congr 1
    · apply Finset.sum_congr rfl; intro ℓ hℓ
      simp only [hsp, Finset.mem_filter] at hℓ
      exact abs_of_nonneg (by linarith [hℓ.2])
    · apply Finset.sum_congr rfl; intro ℓ hℓ
      simp only [hsp, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hℓ
      rw [abs_of_neg (by linarith)]; ring
  have h2 : ∑ ℓ ∈ spᶜ, (p ℓ - q ℓ) = ∑ ℓ ∈ sp, (q ℓ - p ℓ) := by
    have e1 := hsplit p
    have e2 := hsplit q
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    linarith
  rw [h1, h2, Finset.sum_sub_distrib]
  have := h sp
  linarith

end tv

section gibbsfacts

variable {n : ℕ}

def fI (I : Finset (Fin n → Bool)) : (Fin n → Bool) → Bool := fun b => decide (b ∉ I)

lemma zeros_fI (I : Finset (Fin n → Bool)) :
    (Finset.univ.filter (fun b => fI I b = false)) = I := by
  ext b; simp [fI]

lemma boolGibbsInf_fI (I : Finset (Fin n → Bool)) (b : Fin n → Bool) :
    boolGibbsInf (fI I) b = (if b ∈ I then (1:ℝ) else 0) / I.card := by
  unfold boolGibbsInf
  rw [zeros_fI]
  congr 1
  simp [fI]

lemma boolGibbs_nonneg (β : ℝ) (f : (Fin n → Bool) → Bool) (b : Fin n → Bool) :
    0 ≤ boolGibbs β f b := by
  unfold boolGibbs
  apply div_nonneg (Real.exp_pos _).le
  exact Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)

lemma boolGibbs_sum (β : ℝ) (f : (Fin n → Bool) → Bool) : ∑ b, boolGibbs β f b = 1 := by
  unfold boolGibbs
  rw [← Finset.sum_div]
  apply div_self
  apply ne_of_gt
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

lemma boolGibbsInf_nonneg (f : (Fin n → Bool) → Bool) (b : Fin n → Bool) :
    0 ≤ boolGibbsInf f b := by
  unfold boolGibbsInf
  apply div_nonneg _ (Nat.cast_nonneg _)
  split_ifs <;> norm_num

lemma boolGibbsInf_sum (f : (Fin n → Bool) → Bool) (hf : ∃ b, f b = false) :
    ∑ b, boolGibbsInf f b = 1 := by
  unfold boolGibbsInf
  rw [← Finset.sum_div]
  obtain ⟨b₀, hb₀⟩ := hf
  have hpos : 0 < ((Finset.univ.filter fun b' => f b' = false).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨b₀, by simp [hb₀]⟩
  rw [div_eq_one_iff_eq hpos.ne']
  rw [← Finset.sum_filter]
  simp

lemma gibbs_entry (β : ℝ) (f : (Fin n → Bool) → Bool) (b : Fin n → Bool) :
    (gibbs β (diagHam f) b b).re = boolGibbs β f b := by
  rw [gibbs_diagHam, diagonal_apply_eq, Complex.ofReal_re]

lemma expect_gibbs {M : ℕ} (β : ℝ) (f : (Fin n → Bool) → Bool)
    (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (o : Fin M → (Fin n → Bool) → ℝ) (hO : ∀ i, O i = diagonal (fun b => ((o i b : ℝ) : ℂ)))
    (i : Fin M) : expect (gibbs β (diagHam f)) (O i) = ∑ b, boolGibbs β f b * o i b := by
  rw [gibbs_diagHam, hO, expect_diag]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

lemma tv_shift {X : Type*} [Fintype X] (p q o : X → ℝ) (ho : ∀ x, |o x| ≤ 1) :
    |∑ x, p x * o x - ∑ x, q x * o x| ≤ ∑ x, |p x - q x| := by
  rw [← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun x _ => ?_))
  rw [← sub_mul, abs_mul]
  calc |p x - q x| * |o x| ≤ |p x - q x| * 1 := mul_le_mul_of_nonneg_left (ho x) (abs_nonneg _)
    _ = |p x - q x| := mul_one _

end gibbsfacts

section step1

variable {n M S T : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Classical in
lemma step1 (alg : SampleQueryAlg n M S T W) (f : (Fin n → Bool) → Bool) (hf : ∃ b, f b = false)
    (β r ε : ℝ) (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (o : Fin M → (Fin n → Bool) → ℝ) (hO : ∀ i, O i = diagonal (fun b => ((o i b : ℝ) : ℂ)))
    (ho : ∀ i b, |o i b| ≤ 1) (e : Fin M → ℝ)
    (he : ∀ i, ∑ b, boolGibbsInf f b * o i b = e i)
    (hβ : Real.log 2 * n + r ≤ β) :
    sqSuccess alg β O f ε ≤
      ∑ y : Fin S → (Fin n → Bool), (∏ s, boolGibbsInf f (y s)) *
        ∑ x, (if ∀ i, |alg.out y x i - e i| ≤ ε + 2 * Real.exp (-r) then
          Complex.normSq (queryUnitary (fun j => (alg.U y j : Matrix _ _ ℂ)) (boolPhase f) x alg.x₀)
          else 0)
      + 2 * S * Real.exp (-r) := by
  have htv := lemma_5 n r β f hβ hf
  unfold tvDist at htv
  set p := boolGibbs β f with hp
  set q := boolGibbsInf f with hq
  have hsum : ∑ x, |p x - q x| ≤ 2 * Real.exp (-r) := by linarith
  set V : (Fin S → (Fin n → Bool)) → Matrix (Bool × (Fin n → Bool) × W) (Bool × (Fin n → Bool) × W) ℂ :=
    fun y => queryUnitary (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W)
      (Bool × (Fin n → Bool) × W) ℂ)) (boolPhase f) with hV
  set Φ : (Fin S → (Fin n → Bool)) → ℝ := fun y => ∑ x,
    (if ∀ i, |alg.out y x i - expect (gibbs β (diagHam f)) (O i)| ≤ ε then
      Complex.normSq (V y x alg.x₀) else 0) with hΦ
  set Φ' : (Fin S → (Fin n → Bool)) → ℝ := fun y => ∑ x,
    (if ∀ i, |alg.out y x i - e i| ≤ ε + 2 * Real.exp (-r) then
      Complex.normSq (V y x alg.x₀) else 0) with hΦ'
  have hcol : ∀ y, ∑ x, Complex.normSq (V y x alg.x₀) = 1 :=
    fun y => col_normSq_sum _ (queryUnitary_mem (alg.U y) (boolPhase f)) alg.x₀
  have hΦ0 : ∀ y, 0 ≤ Φ y := fun y => Finset.sum_nonneg (fun x _ => by
    split_ifs <;> simp [Complex.normSq_nonneg])
  have hΦ1 : ∀ y, Φ y ≤ 1 := by
    intro y
    rw [← hcol y]
    apply Finset.sum_le_sum
    intro x _
    split_ifs <;> simp [Complex.normSq_nonneg]
  have hΦΦ' : ∀ y, Φ y ≤ Φ' y := by
    intro y
    apply Finset.sum_le_sum
    intro x _
    by_cases hG : ∀ i, |alg.out y x i - expect (gibbs β (diagHam f)) (O i)| ≤ ε
    · rw [if_pos hG]
      have hG' : ∀ i, |alg.out y x i - e i| ≤ ε + 2 * Real.exp (-r) := by
        intro i
        have h1 := hG i
        rw [expect_gibbs β f O o hO i] at h1
        have h2 := tv_shift p q (o i) (ho i)
        rw [he i] at h2
        calc |alg.out y x i - e i|
            = |(alg.out y x i - ∑ b, p b * o i b) + (∑ b, p b * o i b - e i)| := by ring_nf
          _ ≤ |alg.out y x i - ∑ b, p b * o i b| + |∑ b, p b * o i b - e i| := abs_add_le _ _
          _ ≤ ε + 2 * Real.exp (-r) := by linarith
      rw [if_pos hG']
    · rw [if_neg hG]
      split_ifs <;> simp [Complex.normSq_nonneg]
  have hgibbs : ∀ y : Fin S → (Fin n → Bool),
      (∏ s, (gibbs β (diagHam f) (y s) (y s)).re) = ∏ s, p (y s) := by
    intro y; simp only [gibbs_entry, hp]
  have hS : sqSuccess alg β O f ε = ∑ y, (∏ s, p (y s)) * Φ y := by
    unfold sqSuccess
    apply Finset.sum_congr rfl
    intro y _
    rw [hgibbs y]
  rw [hS]
  have hpt := prod_tv p q (boolGibbs_nonneg β f) (boolGibbsInf_nonneg f) (boolGibbs_sum β f)
    (boolGibbsInf_sum f hf) S Φ hΦ0 hΦ1
  have hq2 : ∑ y, (∏ s, q (y s)) * Φ y ≤ ∑ y, (∏ s, q (y s)) * Φ' y :=
    Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hΦΦ' y)
      (Finset.prod_nonneg (fun s _ => boolGibbsInf_nonneg f _)))
  have hSn : (0:ℝ) ≤ S := Nat.cast_nonneg S
  have h3 : (S:ℝ) * ∑ x, |p x - q x| ≤ S * (2 * Real.exp (-r)) :=
    mul_le_mul_of_nonneg_left hsum hSn
  show ∑ y, (∏ s, p (y s)) * Φ y ≤ ∑ y, (∏ s, q (y s)) * Φ' y + 2 * S * Real.exp (-r)
  nlinarith

end step1

section step3

variable {n M S T : ℕ} {W : Type} [Fintype W] [DecidableEq W]

def Dy (y : Fin S → (Fin n → Bool)) : Finset (Fin n → Bool) := Finset.univ.image y

lemma Dy_subset_iff (y : Fin S → (Fin n → Bool)) (I : Finset (Fin n → Bool)) :
    Dy y ⊆ I ↔ ∀ s, y s ∈ I := by
  unfold Dy
  constructor
  · intro h s; exact h (Finset.mem_image_of_mem y (Finset.mem_univ s))
  · intro h x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact h s

noncomputable def f0 (y : Fin S → (Fin n → Bool)) : (Fin n → Bool) → ℝ :=
  fun b => if b ∈ Dy y then 0 else 1

open Classical in
noncomputable def post {m : ℕ} (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (y : Fin S → (Fin n → Bool)) : ((Fin n → Bool) → Bool) → ℝ := fun f =>
  (((validSubsets K bin cnt).filter (fun I => Dy y ⊆ I)).card : ℝ)⁻¹ *
    ((((validSubsets K bin cnt).filter (fun I => Dy y ⊆ I)).filter (fun I => fI I = f)).card : ℝ)

open Classical in
lemma fiber_sum (A : Finset (Finset (Fin n → Bool))) (h : ((Fin n → Bool) → Bool) → ℝ) :
    ∑ f, ((A.filter (fun I => fI I = f)).card : ℝ) * h f = ∑ I ∈ A, h (fI I) := by
  rw [← Finset.sum_fiberwise A (fun I => fI I) (fun I => h (fI I))]
  apply Finset.sum_congr rfl
  intro f _
  rw [Finset.sum_congr rfl (fun I hI => by rw [(Finset.mem_filter.mp hI).2])]
  simp [Finset.sum_const, nsmul_eq_mul]

lemma prod_post (K : ℕ) (I : Finset (Fin n → Bool)) (y : Fin S → (Fin n → Bool)) :
    (∏ s, (if y s ∈ I then (1:ℝ) / K else 0)) = if Dy y ⊆ I then ((1:ℝ) / K) ^ S else 0 := by
  by_cases h : Dy y ⊆ I
  · rw [if_pos h]
    rw [Dy_subset_iff] at h
    rw [Finset.prod_congr rfl (fun s _ => if_pos (h s)), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · rw [if_neg h]
    rw [Dy_subset_iff] at h
    push_neg at h
    obtain ⟨s, hs⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

open Classical in
lemma step3 (alg : SampleQueryAlg n M S T W) {m : ℕ} (bin : (Fin n → Bool) → Fin m) (K : ℕ)
    (cnt : Fin m → ℕ) (η : ℝ) (hη0 : 0 ≤ η)
    (hη : ∀ (D : Finset (Fin n → Bool)) (b : Fin n → Bool), b ∉ D →
        (((validSubsets K bin cnt).filter (fun I => D ⊆ I ∧ b ∈ I)).card : ℝ) ≤
          η * ((validSubsets K bin cnt).filter (fun I => D ⊆ I)).card)
    (G : Finset (Bool × (Fin n → Bool) × W)) (y : Fin S → (Fin n → Bool)) :
    ((validSubsets K bin cnt).card : ℝ)⁻¹ * ∑ I ∈ validSubsets K bin cnt,
      (∏ s, boolGibbsInf (fI I) (y s)) * ∑ x ∈ G, Complex.normSq
        (queryUnitary (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W)
          (Bool × (Fin n → Bool) × W) ℂ)) (boolPhase (fI I)) x alg.x₀)
    ≤ subsetProb K bin cnt y * (∑ x ∈ G, Complex.normSq
        (queryUnitary (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W)
          (Bool × (Fin n → Bool) × W) ℂ)) (f0 y) x alg.x₀) + 4 * T * Real.sqrt η) := by
  set U' : Fin (T + 1) → Matrix (Bool × (Fin n → Bool) × W) (Bool × (Fin n → Bool) × W) ℂ :=
    fun j => (alg.U y j : Matrix _ _ ℂ) with hU'
  set V := validSubsets K bin cnt with hV
  set Vf := V.filter (fun I => Dy y ⊆ I) with hVf
  set Z : ℝ := (Vf.card : ℝ) with hZ
  set Ψ : Finset (Fin n → Bool) → ℝ := fun I => ∑ x ∈ G, Complex.normSq
    (queryUnitary U' (boolPhase (fI I)) x alg.x₀) with hΨ
  have hpi : ∀ I ∈ V, (∏ s, boolGibbsInf (fI I) (y s)) =
      ∏ s, (if y s ∈ I then (1:ℝ) / K else 0) := by
    intro I hI
    have hcard := (mem_valid.mp hI).1
    apply Finset.prod_congr rfl
    intro s _
    rw [boolGibbsInf_fI, hcard]
    split_ifs <;> simp
  have hLHS : ∑ I ∈ V, (∏ s, boolGibbsInf (fI I) (y s)) * Ψ I =
      ((1:ℝ) / K) ^ S * ∑ I ∈ Vf, Ψ I := by
    rw [Finset.sum_congr rfl (fun I hI => by rw [hpi I hI, prod_post]), hVf, Finset.sum_filter,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    split_ifs <;> simp
  have hSP : subsetProb K bin cnt y = (V.card : ℝ)⁻¹ * (((1:ℝ) / K) ^ S * Z) := by
    unfold subsetProb
    congr 1
    rw [Finset.sum_congr rfl (fun I _ => prod_post K I y), hZ, hVf, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  show (V.card : ℝ)⁻¹ * ∑ I ∈ V, (∏ s, boolGibbsInf (fI I) (y s)) * Ψ I ≤ _
  rw [hLHS, hSP]
  have hK0 : (0:ℝ) ≤ ((1:ℝ) / K) ^ S := by positivity
  have hVc : (0:ℝ) ≤ (V.card : ℝ)⁻¹ := by positivity
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have hrest0 : 0 ≤ ∑ x ∈ G, Complex.normSq (queryUnitary U' (f0 y) x alg.x₀) + 4 * T * Real.sqrt η := by
    have := Finset.sum_nonneg (fun x (_ : x ∈ G) => Complex.normSq_nonneg (queryUnitary U' (f0 y) x alg.x₀))
    positivity
  by_cases hZ0 : Vf.card = 0
  · have hVfe : Vf = ∅ := Finset.card_eq_zero.mp hZ0
    rw [hVfe, Finset.sum_empty, hZ, hZ0]
    simp
  have hZpos : 0 < Z := by rw [hZ]; exact_mod_cast Nat.pos_of_ne_zero hZ0
  -- the posterior
  set μ := post (S := S) K bin cnt y with hμ
  have hμ0 : ∀ f, 0 ≤ μ f := fun f => by
    simp only [hμ, post]; positivity
  have hμ1 : ∑ f, μ f = 1 := by
    simp only [hμ, post]
    rw [← Finset.mul_sum]
    have h := fiber_sum Vf (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [← hVf]
    rw [h]
    simp only [← hZ]
    field_simp
  -- Σ_{I∈Vf} Ψ I = Z * Σ_{x∈G} (mixed x x).re
  have hmix : ∑ I ∈ Vf, Ψ I = Z * ∑ x ∈ G, (mixedQueryOutput U' (rho0 alg.x₀) μ x x).re := by
    simp only [hΨ]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mixed_diag]
    have h := fiber_sum Vf (fun f => Complex.normSq (queryUnitary U' (boolPhase f) x alg.x₀))
    rw [← h]
    simp only [hμ, post]
    rw [← hV, ← hVf, ← hZ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    field_simp
  -- trace norm bound via Lemma 7
  have hL7 := lemma_7 (alg.U y) (rho0 alg.x₀) (rho0_density _) μ hμ0 hμ1 (f0 y)
  have hsup : (⨆ b, Real.sqrt (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f0 y b), μ f))
      ≤ Real.sqrt η := by
    apply ciSup_le
    intro b
    apply Real.sqrt_le_sqrt
    simp only [hμ, post]
    rw [← Finset.mul_sum, ← hV, ← hVf, ← hZ]
    have hfib : ∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f0 y b),
        ((Vf.filter (fun I => fI I = f)).card : ℝ) =
        ((Vf.filter (fun I => boolPhase (fI I) b ≠ f0 y b)).card : ℝ) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun I => fI I)
        (t := Finset.univ.filter (fun f => boolPhase f b ≠ f0 y b))]
      · push_cast
        apply Finset.sum_congr rfl
        intro f hf
        rw [Finset.mem_filter] at hf
        congr 2
        ext I
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hf.2⟩, h3⟩
        · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · intro I hI
        simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hI ⊢
        exact hI.2
    rw [hfib]
    by_cases hb : b ∈ Dy y
    · have hempty : Vf.filter (fun I => boolPhase (fI I) b ≠ f0 y b) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro I hI
        simp only [hVf, Finset.mem_filter] at hI
        have hbI : b ∈ I := hI.2 hb
        simp [boolPhase, fI, hbI, f0, hb]
      rw [hempty]
      simp [hη0]
    · have heq : Vf.filter (fun I => boolPhase (fI I) b ≠ f0 y b) =
          V.filter (fun I => Dy y ⊆ I ∧ b ∈ I) := by
        ext I
        simp only [hVf, Finset.mem_filter, boolPhase, fI, f0, hb, if_false]
        by_cases hbI : b ∈ I <;> simp [hbI]
      rw [heq]
      have := hη (Dy y) b hb
      rw [← hVf, ← hZ] at this
      rw [inv_mul_le_iff₀ hZpos]
      linarith
  have htn : traceNorm (mixedQueryOutput U' (rho0 alg.x₀) μ - queryOutput U' (rho0 alg.x₀) (f0 y))
      ≤ 4 * T * Real.sqrt η := by
    have h1 := hL7.1
    have h2 := hL7.2
    have h3 : 2 * (T:ℝ) * (⨆ b, Real.sqrt (∑ f ∈ Finset.univ.filter (fun f => boolPhase f b ≠ f0 y b), μ f))
        ≤ 2 * T * Real.sqrt η := mul_le_mul_of_nonneg_left hsup (by positivity)
    linarith
  have hdiag := diag_le_traceNorm (mixedQueryOutput U' (rho0 alg.x₀) μ - queryOutput U' (rho0 alg.x₀) (f0 y)) G
  have hdiag2 : ∑ x ∈ G, (mixedQueryOutput U' (rho0 alg.x₀) μ x x).re ≤
      ∑ x ∈ G, Complex.normSq (queryUnitary U' (f0 y) x alg.x₀) + 4 * T * Real.sqrt η := by
    have e : ∑ x ∈ G, ((mixedQueryOutput U' (rho0 alg.x₀) μ - queryOutput U' (rho0 alg.x₀) (f0 y)) x x).re
        = ∑ x ∈ G, (mixedQueryOutput U' (rho0 alg.x₀) μ x x).re -
          ∑ x ∈ G, Complex.normSq (queryUnitary U' (f0 y) x alg.x₀) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [Matrix.sub_apply, Complex.sub_re, queryOutput_diag]
    linarith
  rw [hmix]
  have hfin : ((1:ℝ) / K) ^ S * (Z * ∑ x ∈ G, (mixedQueryOutput U' (rho0 alg.x₀) μ x x).re) ≤
      ((1:ℝ) / K) ^ S * Z * (∑ x ∈ G, Complex.normSq (queryUnitary U' (f0 y) x alg.x₀) +
        4 * T * Real.sqrt η) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hK0
    exact mul_le_mul_of_nonneg_left hdiag2 hZpos.le
  calc (V.card : ℝ)⁻¹ * (((1:ℝ) / K) ^ S * (Z * ∑ x ∈ G, (mixedQueryOutput U' (rho0 alg.x₀) μ x x).re))
      ≤ (V.card : ℝ)⁻¹ * (((1:ℝ) / K) ^ S * Z * (∑ x ∈ G, Complex.normSq (queryUnitary U' (f0 y) x alg.x₀) +
        4 * T * Real.sqrt η)) := mul_le_mul_of_nonneg_left hfin hVc
    _ = (V.card : ℝ)⁻¹ * (((1:ℝ) / K) ^ S * Z) * (∑ x ∈ G, Complex.normSq
        (queryUnitary U' (f0 y) x alg.x₀) + 4 * T * Real.sqrt η) := by ring

end step3

section core

variable {n M S T : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Classical in
lemma core (alg : SampleQueryAlg n M S T W) {m : ℕ} (bin : (Fin n → Bool) → Fin m) (K : ℕ)
    (cnt : Fin m → ℕ) (hVne : (validSubsets K bin cnt).Nonempty) (hK : 1 ≤ K)
    (β r ε δ η : ℝ) (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (o : Fin M → (Fin n → Bool) → ℝ) (hO : ∀ i, O i = diagonal (fun b => ((o i b : ℝ) : ℂ)))
    (ho : ∀ i b, |o i b| ≤ 1) (e : Fin M → ℝ)
    (he : ∀ I ∈ validSubsets K bin cnt, ∀ i, ∑ b, boolGibbsInf (fI I) b * o i b = e i)
    (hβ : Real.log 2 * n + r ≤ β)
    (hsucc : ∀ I ∈ validSubsets K bin cnt, 1 - δ ≤ sqSuccess alg β O (fI I) ε)
    (hη0 : 0 ≤ η)
    (hη : ∀ (D : Finset (Fin n → Bool)) (b : Fin n → Bool), b ∉ D →
        (((validSubsets K bin cnt).filter (fun I => D ⊆ I ∧ b ∈ I)).card : ℝ) ≤
          η * ((validSubsets K bin cnt).filter (fun I => D ⊆ I)).card) :
    1 - δ ≤ ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y *
        (∑ x ∈ Finset.univ.filter (fun x => ∀ i, |alg.out y x i - e i| ≤ ε + 2 * Real.exp (-r)),
          Complex.normSq (queryUnitary (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W)
            (Bool × (Fin n → Bool) × W) ℂ)) (f0 y) x alg.x₀) + 4 * T * Real.sqrt η)
      + 2 * S * Real.exp (-r) := by
  set V := validSubsets K bin cnt with hV
  set G : (Fin S → (Fin n → Bool)) → Finset (Bool × (Fin n → Bool) × W) :=
    fun y => Finset.univ.filter (fun x => ∀ i, |alg.out y x i - e i| ≤ ε + 2 * Real.exp (-r)) with hG
  have hstep1 : ∀ I ∈ V, 1 - δ ≤ ∑ y : Fin S → (Fin n → Bool), (∏ s, boolGibbsInf (fI I) (y s)) *
      ∑ x ∈ G y, Complex.normSq (queryUnitary (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W)
            (Bool × (Fin n → Bool) × W) ℂ)) (boolPhase (fI I)) x alg.x₀) + 2 * S * Real.exp (-r) := by
    intro I hI
    have hcard := (mem_valid.mp hI).1
    have hne : ∃ b, fI I b = false := by
      have : 0 < I.card := by omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp this
      exact ⟨b, by simp [fI, hb]⟩
    have h1 := step1 alg (fI I) hne β r ε O o hO ho e (he I hI) hβ
    have h2 := hsucc I hI
    simp only [hG, Finset.sum_filter]
    linarith
  have hVc : (0:ℝ) < V.card := by exact_mod_cast hVne.card_pos
  have havg : 1 - δ ≤ (V.card : ℝ)⁻¹ * ∑ I ∈ V, (∑ y : Fin S → (Fin n → Bool),
      (∏ s, boolGibbsInf (fI I) (y s)) * ∑ x ∈ G y, Complex.normSq (queryUnitary
        (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W) (Bool × (Fin n → Bool) × W) ℂ))
        (boolPhase (fI I)) x alg.x₀)) + 2 * S * Real.exp (-r) := by
    have hsum := Finset.sum_le_sum hstep1
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [← sub_le_iff_le_add, le_inv_mul_iff₀ hVc]
    linarith
  have hswap : (V.card : ℝ)⁻¹ * ∑ I ∈ V, (∑ y : Fin S → (Fin n → Bool),
      (∏ s, boolGibbsInf (fI I) (y s)) * ∑ x ∈ G y, Complex.normSq (queryUnitary
        (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W) (Bool × (Fin n → Bool) × W) ℂ))
        (boolPhase (fI I)) x alg.x₀)) =
      ∑ y : Fin S → (Fin n → Bool), (V.card : ℝ)⁻¹ * ∑ I ∈ V, (∏ s, boolGibbsInf (fI I) (y s)) *
        ∑ x ∈ G y, Complex.normSq (queryUnitary
        (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W) (Bool × (Fin n → Bool) × W) ℂ))
        (boolPhase (fI I)) x alg.x₀) := by
    rw [Finset.sum_comm, Finset.mul_sum]
  have hstep3 := fun y => step3 alg bin K cnt η hη0 hη (G y) y
  have hfin := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hstep3 y)
  rw [hswap] at havg
  simp only [hG] at hfin
  linarith

end core

section fam

lemma fam_card_le (k M : ℕ) (hkM : 2 ^ k ≤ M + 1) :
    ((Finset.univ : Finset (Finset (Fin (k+1)))).filter
      (fun s => (0 : Fin (k+1)) ∈ s ∧ s ≠ Finset.univ)).card ≤ M := by
  set F := (Finset.univ : Finset (Finset (Fin (k+1)))).filter
      (fun s => (0 : Fin (k+1)) ∈ s ∧ s ≠ Finset.univ) with hF
  set E := (Finset.univ : Finset (Fin (k+1))).erase 0 with hE
  have hEc : E.card = k := by rw [hE, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
  have hmaps : ∀ s ∈ F, s.erase 0 ∈ E.powerset.erase E := by
    intro s hs
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.mem_erase, Finset.mem_powerset]
    constructor
    · intro h
      apply hs.2
      have := Finset.insert_erase hs.1
      rw [h, hE, Finset.insert_erase (Finset.mem_univ _)] at this
      exact this.symm
    · intro x hx
      rw [Finset.mem_erase] at hx
      rw [hE, Finset.mem_erase]
      exact ⟨hx.1, Finset.mem_univ _⟩
  have hinj : Set.InjOn (fun s : Finset (Fin (k+1)) => s.erase 0) F := by
    intro s hs t ht hst
    simp only [hF, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and] at hs ht
    simp only at hst
    rw [← Finset.insert_erase hs.1, ← Finset.insert_erase ht.1, hst]
  have h1 := Finset.card_le_card_of_injOn (fun s : Finset (Fin (k+1)) => s.erase 0)
    (fun s hs => hmaps s (Finset.mem_coe.mp hs)) hinj
  rw [Finset.card_erase_of_mem (Finset.mem_powerset_self E), Finset.card_powerset, hEc] at h1
  omega

end fam

section validne

variable {n m : ℕ}

lemma valid_nonempty (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (hsum : ∑ i, cnt i = K)
    (hle : ∀ i, cnt i ≤ (Finset.univ.filter (fun b => bin b = i)).card) :
    (validSubsets K bin cnt).Nonempty := by
  have ht : ∀ i, ∃ t ⊆ Finset.univ.filter (fun b => bin b = i), t.card = cnt i :=
    fun i => Finset.exists_subset_card_eq (hle i)
  choose t ht1 ht2 using ht
  have hbin : ∀ i, ∀ b ∈ t i, bin b = i := by
    intro i b hb
    have := ht1 i hb
    simpa using this
  refine ⟨Finset.univ.biUnion t, ?_⟩
  have hdisj : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint t := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hbi hbj
    exact hij ((hbin i b hbi).symm.trans (hbin j b hbj))
  rw [mem_valid]
  constructor
  · rw [Finset.card_biUnion hdisj]
    simp [ht2, hsum]
  · intro i
    have : (Finset.univ.biUnion t).filter (fun x => bin x = i) = t i := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, hj⟩, hbi⟩
        have := hbin j b hj
        rw [this] at hbi
        rw [← hbi]; exact hj
      · intro hb
        exact ⟨⟨i, hb⟩, hbin i b hb⟩
    rw [this, ht2]

lemma subsetProb_nonneg {S : ℕ} (K : ℕ) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ)
    (y : Fin S → (Fin n → Bool)) : 0 ≤ subsetProb K bin cnt y := by
  unfold subsetProb
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro I _
  apply Finset.prod_nonneg
  intro s _
  split_ifs <;> positivity

open Classical in
lemma subsetProb_sum {S : ℕ} (K : ℕ) (hK : 1 ≤ K) (bin : (Fin n → Bool) → Fin m) (cnt : Fin m → ℕ) :
    ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y ≤ 1 := by
  unfold subsetProb
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h : ∀ I ∈ validSubsets K bin cnt, ∑ y : Fin S → (Fin n → Bool),
      ∏ s, (if y s ∈ I then (1:ℝ) / K else 0) = 1 := by
    intro I hI
    have hcard := (mem_valid.mp hI).1
    rw [← Fintype.prod_sum (fun (_ : Fin S) b => if b ∈ I then (1:ℝ) / K else 0)]
    have : ∑ b : Fin n → Bool, (if b ∈ I then (1:ℝ) / K else 0) = 1 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]
      have : (K:ℝ) ≠ 0 := by positivity
      field_simp
    rw [Finset.prod_congr rfl (fun s _ => this)]
    simp
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases h0 : (validSubsets K bin cnt).card = 0
  · simp [h0]
  · have : (0:ℝ) < (validSubsets K bin cnt).card := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [inv_mul_cancel₀ this.ne']

end validne

section final_helpers

lemma recover {m M : ℕ} (hm : 0 < m) (g : Fin M → Finset (Fin m))
    (hcov : ∀ s : Finset (Fin m), (⟨0, hm⟩ : Fin m) ∈ s → s ≠ Finset.univ → ∃ i, g i = s)
    (p q : Fin m → ℝ) (hp : ∑ ℓ, p ℓ = 1) (hq : ∑ ℓ, q ℓ = 1) (est : Fin M → ℝ) (ε₁ : ℝ)
    (hε₁ : 0 ≤ ε₁)
    (hpe : ∀ i, |est i - (2 * ∑ ℓ ∈ g i, p ℓ - 1)| ≤ ε₁)
    (hqe : ∀ i, |est i - (2 * ∑ ℓ ∈ g i, q ℓ - 1)| ≤ ε₁) :
    tvDist q p ≤ ε₁ := by
  apply tv_of_subsets p q hp hq ε₁
  intro s
  have key : ∀ s : Finset (Fin m), (⟨0, hm⟩ : Fin m) ∈ s → s ≠ Finset.univ →
      |∑ ℓ ∈ s, q ℓ - ∑ ℓ ∈ s, p ℓ| ≤ ε₁ := by
    intro s h0 hu
    obtain ⟨i, rfl⟩ := hcov s h0 hu
    have h1 := hpe i
    have h2 := hqe i
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  have hcompl : ∀ F : Fin m → ℝ, ∑ ℓ ∈ sᶜ, F ℓ = ∑ ℓ, F ℓ - ∑ ℓ ∈ s, F ℓ := by
    intro F; rw [← Finset.sum_add_sum_compl s]; ring
  by_cases h0 : (⟨0, hm⟩ : Fin m) ∈ s
  · by_cases hu : s = Finset.univ
    · subst hu; rw [hp, hq]; linarith
    · exact (abs_le.mp (key s h0 hu)).2
  · have h0' : (⟨0, hm⟩ : Fin m) ∈ sᶜ := Finset.mem_compl.mpr h0
    by_cases hu : sᶜ = Finset.univ
    · have hs : s = ∅ := (Finset.compl_eq_univ_iff s).mp hu
      subst hs; simp; linarith
    · have := key sᶜ h0' hu
      rw [hcompl q, hcompl p, hp, hq] at this
      rw [abs_le] at this
      linarith [this.1]

lemma e_formula {n m : ℕ} (K : ℕ) (hK : 1 ≤ K) (bin : (Fin n → Bool) → Fin m)
    (cnt : Fin m → ℕ) (I : Finset (Fin n → Bool)) (hI : I ∈ validSubsets K bin cnt)
    (s : Finset (Fin m)) :
    ∑ b, boolGibbsInf (fI I) b * (if bin b ∈ s then (1:ℝ) else -1) =
      2 * ∑ ℓ ∈ s, (cnt ℓ : ℝ) / K - 1 := by
  have hcard := (mem_valid.mp hI).1
  have hcnt := (mem_valid.mp hI).2
  have hK0 : (K:ℝ) ≠ 0 := by positivity
  simp only [boolGibbsInf_fI, hcard]
  have h1 : ∑ b, (if b ∈ I then (1:ℝ) else 0) / K * (if bin b ∈ s then 1 else -1) =
      (1 / K) * ∑ b ∈ I, (if bin b ∈ s then (1:ℝ) else -1) := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b => b ∈ I)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h0 : ∑ b ∈ Finset.univ.filter (fun b => b ∉ I),
        (if b ∈ I then (1:ℝ) else 0) / K * (if bin b ∈ s then 1 else -1) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      simp only [Finset.mem_filter] at hb
      simp [hb.2]
    rw [h0, add_zero]
    apply Finset.sum_congr rfl
    intro b hb
    simp [hb]
  rw [h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hsplit := Finset.card_filter_add_card_filter_not (s := I) (fun b => bin b ∈ s)
  have hfib : ((I.filter (fun b => bin b ∈ s)).card : ℝ) = ∑ ℓ ∈ s, (cnt ℓ : ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := bin) (t := s)]
    · push_cast
      apply Finset.sum_congr rfl
      intro ℓ hℓ
      rw [← hcnt ℓ]
      congr 2
      ext b
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hℓ⟩, h3⟩
    · intro b hb
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hb
      exact hb.2
  have hsplit' : ((I.filter (fun b => bin b ∈ s)).card : ℝ) +
      ((I.filter (fun b => ¬ bin b ∈ s)).card : ℝ) = K := by
    rw [← hcard]; exact_mod_cast hsplit
  rw [← Finset.sum_div, ← hfib]
  field_simp
  linarith

end final_helpers


section algC

variable {n M S T : ℕ} {W : Type} [Fintype W] [DecidableEq W]

/-- weight of outcome `x` when the queries use the dummy oracle `f0 y` -/
noncomputable def wt (alg : SampleQueryAlg n M S T W) (y : Fin S → (Fin n → Bool))
    (x : Bool × (Fin n → Bool) × W) : ℝ :=
  Complex.normSq (queryUnitary (fun j => (alg.U y j : Matrix (Bool × (Fin n → Bool) × W)
      (Bool × (Fin n → Bool) × W) ℂ)) (f0 y) x alg.x₀)

open Classical in
/-- recovery of a distribution on the bins from the estimates -/
noncomputable def recov {m : ℕ} (alg : SampleQueryAlg n M S T W) (g : Fin M → Finset (Fin m))
    (ε₁ : ℝ) (y : Fin S → (Fin n → Bool)) (x : Bool × (Fin n → Bool) × W) : Fin m → ℝ :=
  if h : ∃ q : Fin m → ℝ, ∑ ℓ, q ℓ = 1 ∧ ∀ i, |alg.out y x i - (2 * ∑ ℓ ∈ g i, q ℓ - 1)| ≤ ε₁
  then h.choose else 0

/-- the classical algorithm: run `alg` with the dummy oracle, then recover. -/
noncomputable def algC {m : ℕ} (alg : SampleQueryAlg n M S T W) (g : Fin M → Finset (Fin m))
    (ε₁ : ℝ) (y : Fin S → (Fin n → Bool)) : MeasureTheory.Measure (Fin m → ℝ) :=
  ∑ x, ENNReal.ofReal (wt alg y x) • MeasureTheory.Measure.dirac (recov alg g ε₁ y x)

lemma wt_nonneg (alg : SampleQueryAlg n M S T W) (y) (x) : 0 ≤ wt alg y x := Complex.normSq_nonneg _

lemma wt_sum (alg : SampleQueryAlg n M S T W) (y : Fin S → (Fin n → Bool)) : ∑ x, wt alg y x = 1 :=
  col_normSq_sum _ (queryUnitary_mem (alg.U y) (f0 y)) alg.x₀

lemma algC_univ {m : ℕ} (alg : SampleQueryAlg n M S T W) (g : Fin M → Finset (Fin m)) (ε₁ : ℝ)
    (y : Fin S → (Fin n → Bool)) : algC alg g ε₁ y Set.univ = 1 := by
  simp only [algC, MeasureTheory.Measure.finsetSum_apply, MeasureTheory.Measure.smul_apply,
    MeasureTheory.measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => wt_nonneg alg y x), wt_sum alg y, ENNReal.ofReal_one]

lemma algC_prob {m : ℕ} (alg : SampleQueryAlg n M S T W) (g : Fin M → Finset (Fin m)) (ε₁ : ℝ)
    (y : Fin S → (Fin n → Bool)) : MeasureTheory.IsProbabilityMeasure (algC alg g ε₁ y) :=
  ⟨algC_univ alg g ε₁ y⟩

open Classical in
lemma algC_lower {m : ℕ} (alg : SampleQueryAlg n M S T W) (g : Fin M → Finset (Fin m)) (ε₁ : ℝ)
    (y : Fin S → (Fin n → Bool)) (Gx : Finset (Bool × (Fin n → Bool) × W)) (Gv : Set (Fin m → ℝ))
    (hmem : ∀ x ∈ Gx, recov alg g ε₁ y x ∈ Gv) :
    ∑ x ∈ Gx, wt alg y x ≤ (algC alg g ε₁ y Gv).toReal := by
  have hfin : algC alg g ε₁ y Gv ≠ ⊤ := by
    apply ne_top_of_le_ne_top (b := algC alg g ε₁ y Set.univ)
      (by rw [algC_univ]; exact ENNReal.one_ne_top)
    exact MeasureTheory.measure_mono (Set.subset_univ _)
  have hsum : ∑ x ∈ Gx, ENNReal.ofReal (wt alg y x) ≤ algC alg g ε₁ y Gv := by
    simp only [algC, MeasureTheory.Measure.finsetSum_apply, MeasureTheory.Measure.smul_apply,
      smul_eq_mul]
    calc ∑ x ∈ Gx, ENNReal.ofReal (wt alg y x)
        = ∑ x ∈ Gx, ENNReal.ofReal (wt alg y x) *
            MeasureTheory.Measure.dirac (recov alg g ε₁ y x) Gv := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [MeasureTheory.Measure.dirac_apply_of_mem (hmem x hx), mul_one]
      _ ≤ ∑ x, ENNReal.ofReal (wt alg y x) * MeasureTheory.Measure.dirac (recov alg g ε₁ y x) Gv :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h1 := (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr (fun x _ => ENNReal.ofReal_ne_top))
    hfin).mpr hsum
  rw [ENNReal.toReal_sum (fun x _ => ENNReal.ofReal_ne_top)] at h1
  simp only [ENNReal.toReal_ofReal (wt_nonneg alg y _)] at h1
  exact h1

lemma recov_good {m : ℕ} (hm : 0 < m) (alg : SampleQueryAlg n M S T W) (g : Fin M → Finset (Fin m))
    (hcov : ∀ s : Finset (Fin m), (⟨0, hm⟩ : Fin m) ∈ s → s ≠ Finset.univ → ∃ i, g i = s)
    (ε₁ : ℝ) (hε₁ : 0 ≤ ε₁) (y : Fin S → (Fin n → Bool)) (x : Bool × (Fin n → Bool) × W)
    (p : Fin m → ℝ) (hp : ∑ ℓ, p ℓ = 1)
    (hx : ∀ i, |alg.out y x i - (2 * ∑ ℓ ∈ g i, p ℓ - 1)| ≤ ε₁) :
    tvDist (recov alg g ε₁ y x) p ≤ ε₁ := by
  classical
  have hex : ∃ q : Fin m → ℝ, ∑ ℓ, q ℓ = 1 ∧
      ∀ i, |alg.out y x i - (2 * ∑ ℓ ∈ g i, q ℓ - 1)| ≤ ε₁ := ⟨p, hp, hx⟩
  have hvq : recov alg g ε₁ y x = hex.choose := by
    unfold recov; rw [dif_pos hex]
  rw [hvq]
  exact recover hm g hcov p hex.choose hp hex.choose_spec.1 (alg.out y x) ε₁ hε₁ hx hex.choose_spec.2

end algC

section succ

variable {n M S T : ℕ} {W : Type} [Fintype W] [DecidableEq W]

open Classical in
lemma succ_lemma (alg : SampleQueryAlg n M S T W) {m : ℕ} (hm0 : 0 < m)
    (bin : (Fin n → Bool) → Fin m) (K : ℕ) (hK1 : 1 ≤ K) (L : ℕ)
    (hBl : ∀ ℓ : Fin m, (L : ℝ) ≤ ((Finset.univ.filter (fun b => bin b = ℓ)).card : ℝ))
    (hKL : (K:ℝ) < L)
    (g : Fin M → Finset (Fin m))
    (hcov : ∀ s : Finset (Fin m), (⟨0, hm0⟩ : Fin m) ∈ s → s ≠ Finset.univ → ∃ i, g i = s)
    (O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hO : ∀ i, O i = diagonal (fun b => (((if bin b ∈ g i then (1:ℝ) else -1) : ℝ) : ℂ)))
    (β r ε δ ε' : ℝ) (hβ : Real.log 2 * n + r ≤ β)
    (hε₁0 : 0 ≤ ε + 2 * Real.exp (-r)) (hε₁ε' : ε + 2 * Real.exp (-r) ≤ ε')
    (hsucc : ∀ f : (Fin n → Bool) → Bool, (Finset.univ.filter (fun b => f b = false)).card = K →
      1 - δ ≤ sqSuccess alg β O f ε)
    (hS2 : 2 * (S:ℝ) * Real.exp (-r) ≤ δ / 8)
    (hTη : 4 * (T:ℝ) * Real.sqrt ((K:ℝ) / ((L:ℝ) - K)) ≤ δ / 8)
    (cnt : Fin m → ℕ) (hcnt : ∑ i, cnt i = K) :
    1 - 5 * δ / 4 ≤ algSuccess (subsetProb K bin cnt) (algC alg g (ε + 2 * Real.exp (-r)))
        {v | tvDist v (fun i => (cnt i : ℝ) / K) ≤ ε'} := by
  set ε₁ := ε + 2 * Real.exp (-r) with hε₁
  set η : ℝ := (K:ℝ) / ((L:ℝ) - K) with hη
  have hKR : (0:ℝ) < K := by exact_mod_cast hK1
  have hLK0 : 0 < (L:ℝ) - K := by linarith
  have hη0 : 0 ≤ η := by positivity
  have hcK : ∀ ℓ, cnt ℓ ≤ K := fun ℓ => by
    rw [← hcnt]; exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ ℓ)
  have hle : ∀ ℓ, cnt ℓ ≤ (Finset.univ.filter (fun b => bin b = ℓ)).card := by
    intro ℓ
    have h2 := hBl ℓ
    have h3 : (cnt ℓ : ℝ) ≤ ((Finset.univ.filter (fun b => bin b = ℓ)).card : ℝ) := by
      have : (cnt ℓ : ℝ) ≤ K := by exact_mod_cast hcK ℓ
      linarith
    exact_mod_cast h3
  have hVne := valid_nonempty K bin cnt hcnt hle
  set o : Fin M → (Fin n → Bool) → ℝ := fun i b => if bin b ∈ g i then 1 else -1 with ho
  have ho1 : ∀ i b, |o i b| ≤ 1 := by
    intro i b; simp only [ho]; split_ifs <;> norm_num
  set e : Fin M → ℝ := fun i => 2 * ∑ ℓ ∈ g i, (cnt ℓ : ℝ) / K - 1 with he
  have he' : ∀ I ∈ validSubsets K bin cnt, ∀ i, ∑ b, boolGibbsInf (fI I) b * o i b = e i :=
    fun I hI i => e_formula K hK1 bin cnt I hI (g i)
  have hsuccV : ∀ I ∈ validSubsets K bin cnt, 1 - δ ≤ sqSuccess alg β O (fI I) ε := by
    intro I hI
    apply hsucc
    rw [zeros_fI]
    exact (mem_valid.mp hI).1
  have hηpost : ∀ (D : Finset (Fin n → Bool)) (b : Fin n → Bool), b ∉ D →
      (((validSubsets K bin cnt).filter (fun I => D ⊆ I ∧ b ∈ I)).card : ℝ) ≤
        η * ((validSubsets K bin cnt).filter (fun I => D ⊆ I)).card := by
    intro D b hb
    have hpm := posterior_marginal K bin cnt D b hb
    set A := ((validSubsets K bin cnt).filter (fun I => D ⊆ I ∧ b ∈ I)).card with hA
    set Z := ((validSubsets K bin cnt).filter (fun I => D ⊆ I)).card with hZ
    set B := (Finset.univ.filter (fun x => bin x = bin b)).card with hB
    have hcB := hle (bin b)
    have hcK' : (cnt (bin b) : ℝ) ≤ K := by exact_mod_cast hcK (bin b)
    have hBL : (L:ℝ) ≤ B := hBl (bin b)
    have hpmR : (A : ℝ) * ((B : ℝ) - cnt (bin b)) ≤ (Z : ℝ) * cnt (bin b) := by
      have h' : ((A * (B - cnt (bin b)) : ℕ) : ℝ) ≤ ((Z * cnt (bin b) : ℕ) : ℝ) := by
        exact_mod_cast hpm
      have hcB' : cnt (bin b) ≤ B := hcB
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hcB'] at h'
      exact h'
    have hA0 : (0:ℝ) ≤ A := Nat.cast_nonneg A
    have hZ0 : (0:ℝ) ≤ Z := Nat.cast_nonneg Z
    have hc0 : (0:ℝ) ≤ cnt (bin b) := Nat.cast_nonneg _
    rw [hη, div_mul_eq_mul_div, le_div_iff₀ hLK0]
    have h1 : (A:ℝ) * ((L:ℝ) - K) ≤ (A:ℝ) * ((B:ℝ) - cnt (bin b)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA0
    have h2 : (Z:ℝ) * cnt (bin b) ≤ (K:ℝ) * Z := by
      rw [mul_comm (K:ℝ)]; exact mul_le_mul_of_nonneg_left hcK' hZ0
    linarith
  have hcore := core alg bin K cnt hVne hK1 β r ε δ η O o (fun i => hO i) ho1 e he'
    hβ hsuccV hη0 hηpost
  set Gv := {v : Fin m → ℝ | tvDist v (fun i => (cnt i : ℝ) / K) ≤ ε'} with hGv
  have hpoint : ∀ y, ∑ x ∈ Finset.univ.filter (fun x => ∀ i, |alg.out y x i - e i| ≤ ε₁),
      wt alg y x ≤ (algC alg g ε₁ y Gv).toReal := by
    intro y
    apply algC_lower
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    set p : Fin m → ℝ := fun ℓ => (cnt ℓ : ℝ) / K with hp
    have hp1 : ∑ ℓ, p ℓ = 1 := by
      simp only [hp]; rw [← Finset.sum_div]
      have : (∑ ℓ, (cnt ℓ : ℝ)) = K := by exact_mod_cast hcnt
      rw [this]; exact div_self hKR.ne'
    have := recov_good hm0 alg g hcov ε₁ hε₁0 y x p hp1 (fun i => hx i)
    show tvDist (recov alg g ε₁ y x) (fun i => (cnt i : ℝ) / K) ≤ ε'
    linarith
  have hspsum := subsetProb_sum (S := S) K hK1 bin cnt
  have hsp0 := fun y => subsetProb_nonneg (S := S) K bin cnt y
  unfold algSuccess
  have hmain : ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y *
      (∑ x ∈ Finset.univ.filter (fun x => ∀ i, |alg.out y x i - e i| ≤ ε₁),
        wt alg y x + 4 * T * Real.sqrt η) ≤
      ∑ y, subsetProb K bin cnt y * (algC alg g ε₁ y Gv).toReal + 4 * T * Real.sqrt η := by
    calc ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y *
        (∑ x ∈ Finset.univ.filter (fun x => ∀ i, |alg.out y x i - e i| ≤ ε₁),
          wt alg y x + 4 * T * Real.sqrt η)
        ≤ ∑ y, (subsetProb K bin cnt y * (algC alg g ε₁ y Gv).toReal +
            subsetProb K bin cnt y * (4 * T * Real.sqrt η)) := by
          apply Finset.sum_le_sum
          intro y _
          rw [mul_add]
          have := mul_le_mul_of_nonneg_left (hpoint y) (hsp0 y)
          linarith
      _ = ∑ y, subsetProb K bin cnt y * (algC alg g ε₁ y Gv).toReal +
            (∑ y, subsetProb K bin cnt y) * (4 * T * Real.sqrt η) := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ _ := by
          have hc0 : 0 ≤ 4 * (T:ℝ) * Real.sqrt η := by positivity
          have := mul_le_mul_of_nonneg_right hspsum hc0
          linarith
  have hcore' : 1 - δ ≤ ∑ y : Fin S → (Fin n → Bool), subsetProb K bin cnt y *
      (∑ x ∈ Finset.univ.filter (fun x => ∀ i, |alg.out y x i - e i| ≤ ε₁),
        wt alg y x + 4 * T * Real.sqrt η) + 2 * S * Real.exp (-r) := hcore
  linarith

end succ

section params

lemma param_L (N' m K : ℕ) (δ : ℝ) (hm0 : 0 < m) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hN'Q : 4096 * (m:ℝ) * (K + 1) / δ ^ 2 + 1 ≤ N') :
    (16:ℝ) ^ N' * 2048 * (K + 1) / δ ^ 2 ≤ ((2 ^ (6 * N') / m : ℕ) : ℝ) - K ∧
    (m:ℝ) * K ≤ ((2 ^ (6 * N') : ℕ) : ℝ) := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm0
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hδ2 : δ ^ 2 < 1 := by nlinarith only [hδ0, hδ1]
  have hδ2p : 0 < δ ^ 2 := by positivity
  have h4N : (N':ℝ) ≤ (4:ℝ) ^ N' := by
    have := Nat.lt_two_pow_self (n := N')
    have h2 : (2:ℝ) ^ N' ≤ (4:ℝ) ^ N' := pow_le_pow_left₀ (by norm_num) (by norm_num) N'
    have h3 : (N':ℝ) < (2:ℝ) ^ N' := by exact_mod_cast this
    linarith
  have h2n : ((2 ^ (6 * N') : ℕ) : ℝ) = (16:ℝ) ^ N' * (4:ℝ) ^ N' := by
    push_cast; rw [pow_mul, ← mul_pow]; norm_num
  set Q : ℝ := 4096 * (m:ℝ) * (K + 1) / δ ^ 2 with hQ
  have hQpos : 0 < Q := by positivity
  have h16 : (1:ℝ) ≤ (16:ℝ) ^ N' := one_le_pow₀ (by norm_num)
  have h2nQ : (16:ℝ) ^ N' * Q ≤ ((2 ^ (6 * N') : ℕ) : ℝ) := by
    rw [h2n]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  set L := 2 ^ (6 * N') / m with hL
  have hLm : ((2 ^ (6 * N') : ℕ) : ℝ) / m - 1 ≤ (L : ℝ) := by
    have h1 := Nat.div_add_mod (2 ^ (6 * N')) m
    have h2 := Nat.mod_lt (2 ^ (6 * N')) hm0
    have h3 : ((2 ^ (6 * N') : ℕ) : ℝ) = m * L + ((2 ^ (6 * N') % m : ℕ) : ℝ) := by
      rw [hL]; exact_mod_cast h1.symm
    have h4 : ((2 ^ (6 * N') % m : ℕ) : ℝ) ≤ m - 1 := by
      have : 2 ^ (6 * N') % m ≤ m - 1 := by omega
      have h5 : ((2 ^ (6 * N') % m : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega)] at h5; simpa using h5
    rw [div_sub_one hmR.ne', div_le_iff₀ hmR]
    nlinarith only [h3, h4]
  have hQK : (K:ℝ) + 1 ≤ Q := by
    rw [hQ, le_div_iff₀ hδ2p]
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith only [hm1, hK0, hδ2, hδ2p]
  constructor
  · have h1 : (16:ℝ) ^ N' * 4096 * (K + 1) / δ ^ 2 ≤ ((2 ^ (6 * N') : ℕ) : ℝ) / m := by
      rw [le_div_iff₀ hmR]
      calc (16:ℝ) ^ N' * 4096 * (K + 1) / δ ^ 2 * m = (16:ℝ) ^ N' * Q := by rw [hQ]; ring
        _ ≤ _ := h2nQ
    have h2 : (K:ℝ) + 1 ≤ (16:ℝ) ^ N' * 2048 * (K + 1) / δ ^ 2 := by
      rw [le_div_iff₀ hδ2p]
      nlinarith only [h16, hK0, hδ2, hδ2p]
    have h3 : (16:ℝ) ^ N' * 4096 * (K + 1) / δ ^ 2 =
        2 * ((16:ℝ) ^ N' * 2048 * (K + 1) / δ ^ 2) := by ring
    linarith
  · have h1 : (m:ℝ) * K ≤ Q := by
      rw [hQ, le_div_iff₀ hδ2p]
      have hm0' : (0:ℝ) ≤ m := hmR.le
      nlinarith only [mul_nonneg (mul_nonneg hm0' hK0) (sub_nonneg.mpr hδ2.le), mul_nonneg hm0' hK0, hm0']
    nlinarith only [h1, h2nQ, h16, hQpos]

lemma param_eta (N' K L T : ℕ) (δ : ℝ) (hδ0 : 0 < δ)
    (hLK : (16:ℝ) ^ N' * 2048 * (K + 1) / δ ^ 2 ≤ (L:ℝ) - K) (hT4 : (T:ℝ) ≤ (4:ℝ) ^ N') :
    (K:ℝ) < L ∧ 4 * (T:ℝ) * Real.sqrt ((K:ℝ) / ((L:ℝ) - K)) ≤ δ / 8 := by
  have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
  have hT0 : (0:ℝ) ≤ T := Nat.cast_nonneg T
  have hδ2p : 0 < δ ^ 2 := by positivity
  have hpos : (0:ℝ) < (16:ℝ) ^ N' * 2048 * (K + 1) / δ ^ 2 := by positivity
  have hLK0 : 0 < (L:ℝ) - K := by linarith
  refine ⟨by linarith, ?_⟩
  set η : ℝ := (K:ℝ) / ((L:ℝ) - K) with hη
  have hη0 : 0 ≤ η := by positivity
  have hηb : η ≤ δ ^ 2 / (2048 * (16:ℝ) ^ N') := by
    rw [hη, div_le_div_iff₀ hLK0 (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hLK hδ2p.le
    have h2 : δ ^ 2 * ((16:ℝ) ^ N' * 2048 * (K + 1) / δ ^ 2) = (16:ℝ) ^ N' * 2048 * (K + 1) := by
      field_simp
    rw [h2] at h1
    have hX : (0:ℝ) < (16:ℝ) ^ N' := pow_pos (by norm_num) N'
    nlinarith only [h1, hK0, hδ2p, hX]
  have h1 : (4 * (T:ℝ)) ^ 2 * η ≤ (δ / 8) ^ 2 := by
    have h2 : (4 * (T:ℝ)) ^ 2 ≤ 16 * ((16:ℝ) ^ N') := by
      have h3 : (T:ℝ) ^ 2 ≤ ((4:ℝ) ^ N') ^ 2 := pow_le_pow_left₀ hT0 hT4 2
      have h4 : ((4:ℝ) ^ N') ^ 2 = (16:ℝ) ^ N' := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4] at h3
      nlinarith only [h3]
    calc (4 * (T:ℝ)) ^ 2 * η ≤ (16 * (16:ℝ) ^ N') * (δ ^ 2 / (2048 * (16:ℝ) ^ N')) :=
          mul_le_mul h2 hηb hη0 (by positivity)
      _ = δ ^ 2 / 128 := by field_simp; ring
      _ ≤ (δ / 8) ^ 2 := by nlinarith only [hδ2p]
  have h3 : 4 * (T:ℝ) * Real.sqrt η = Real.sqrt ((4 * (T:ℝ)) ^ 2 * η) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [h3]
  calc Real.sqrt ((4 * (T:ℝ)) ^ 2 * η) ≤ Real.sqrt ((δ / 8) ^ 2) := Real.sqrt_le_sqrt h1
    _ = δ / 8 := Real.sqrt_sq (by positivity)

lemma param_final (c₀ ε δ : ℝ) (M m : ℕ) (hc₀ : 0 < c₀) (hε0 : 0 < ε) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 10) (hM : 1 ≤ M) (hMm : M < 2 ^ m) :
    c₀ / 4 * Real.log (M / δ) / ε ^ 2 ≤ c₀ * ((m:ℝ) + Real.log (1 / (5 * δ / 4))) / (5 * ε / 4) ^ 2 := by
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hmlog : Real.log M ≤ m := by
    have h1 : (M:ℝ) < (2:ℝ) ^ m := by exact_mod_cast hMm
    have hM0 : (0:ℝ) < M := by exact_mod_cast hM
    have h2 : Real.log M < Real.log ((2:ℝ) ^ m) := Real.log_lt_log hM0 h1
    rw [Real.log_pow] at h2
    have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith only [h2, hm0, hlog2, hl2]
  have hlogδ' : Real.log (1 / δ) / 2 ≤ Real.log (1 / (5 * δ / 4)) := by
    have h1 : Real.log (1 / (5 * δ / 4)) = Real.log (1 / δ) - Real.log (5 / 4) := by
      rw [show 1 / (5 * δ / 4) = (1 / δ) / (5 / 4) by field_simp, Real.log_div (by positivity)
        (by norm_num)]
    have h2 : 2 * Real.log (5 / 4) ≤ Real.log (1 / δ) := by
      rw [← Real.log_rpow (by norm_num)]
      apply Real.log_le_log (by positivity)
      rw [show ((5:ℝ) / 4) ^ (2:ℝ) = 25 / 16 by norm_num]
      rw [le_div_iff₀ hδ0]; linarith
    linarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  have hlogsplit : Real.log (M / δ) = Real.log M + Real.log (1 / δ) := by
    have hM0 : (0:ℝ) < M := by exact_mod_cast hM
    rw [div_eq_mul_one_div, Real.log_mul hM0.ne' (by positivity)]
  have hlogδ0 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hsum : Real.log (M / δ) / 2 ≤ (m:ℝ) + Real.log (1 / (5 * δ / 4)) := by
    rw [hlogsplit]; linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  rw [div_le_div_iff₀ hε2 (by positivity)]
  have h1 : c₀ / 4 * Real.log (M / δ) * (5 * ε / 4) ^ 2 =
      (25 / 32) * (c₀ * (Real.log (M / δ) / 2) * ε ^ 2) := by ring
  rw [h1]
  have h2 : c₀ * (Real.log (M / δ) / 2) * ε ^ 2 ≤ c₀ * ((m:ℝ) + Real.log (1 / (5 * δ / 4))) * ε ^ 2 := by
    apply mul_le_mul_of_nonneg_right _ hε2.le
    exact mul_le_mul_of_nonneg_left hsum hc₀.le
  have h3 : 0 ≤ c₀ * (Real.log (M / δ) / 2) * ε ^ 2 := by
    have : 0 ≤ Real.log (M / δ) := by rw [hlogsplit]; linarith
    positivity
  linarith

end params

end T2aux

open T2aux in
theorem solution :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
    ∀ (ε δ : ℝ) (M : ℕ), 0 < ε → ε < 1 / 10 → 0 < δ → δ < 1 / 10 → 1 ≤ M →
    ∃ n : ℕ, c₁ * Real.log (Real.log ((M : ℝ) + 1) / (ε * δ)) ≤ n ∧
    ∃ O : Fin M → Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      (∀ i, (O i).IsHermitian ∧ opNorm (O i) ≤ 1) ∧
    ∃ β : ℝ, 0 ≤ β ∧ β ≤ C * n ∧
    ∃ 𝓗 : Set ((Fin n → Bool) → Bool), 𝓗.Nonempty ∧
    ∀ (S T : ℕ) (W : Type) [Fintype W] [DecidableEq W] (alg : SampleQueryAlg n M S T W),
      (T : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 3) →
      (∀ f ∈ 𝓗, 1 - δ ≤ sqSuccess alg β O f ε) →
      c₂ * Real.log (M / δ) / ε ^ 2 ≤ S := by
  classical
  obtain ⟨C₀, c₀, hC₀, hc₀, hcor⟩ := corollary_3
  refine ⟨1, c₀ / 4, 1, one_pos, by positivity, one_pos, ?_⟩
  intro ε δ M hε0 hε1 hδ0 hδ1 hM
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 (M + 1) := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by rw [hk]; exact Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hkM : 2 ^ k ≤ M + 1 := by rw [hk]; exact Nat.pow_log_le_self 2 (by omega)
  have hMk : M + 1 < 2 ^ (k + 1) := by rw [hk]; exact Nat.lt_pow_succ_log_self (by norm_num) (M + 1)
  obtain ⟨m, hm⟩ : ∃ m, m = k + 1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by omega
  have hm2 : 2 ≤ m := by omega
  obtain ⟨K, hK⟩ : ∃ K : ℕ,
      K = ⌈C₀ * ((m:ℝ) ^ 2 + Real.log (1 / (5 * δ / 4)) ^ 2) / ((5 * ε / 4) ^ 4 * (5 * δ / 4))⌉₊ + 1 :=
    ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by omega
  have hKbound : C₀ * ((m:ℝ) ^ 2 + Real.log (1 / (5 * δ / 4)) ^ 2) / ((5 * ε / 4) ^ 4 * (5 * δ / 4))
      ≤ K := by
    rw [hK]; push_cast
    linarith [Nat.le_ceil (C₀ * ((m:ℝ) ^ 2 + Real.log (1 / (5 * δ / 4)) ^ 2) /
      ((5 * ε / 4) ^ 4 * (5 * δ / 4)))]
  have hMδ : 1 < (M:ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    have : (1:ℝ) ≤ M := by exact_mod_cast hM
    linarith
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = c₀ / 4 * Real.log (M / δ) / ε ^ 2 := ⟨_, rfl⟩
  have hS₀0 : 0 ≤ S₀ := by rw [hS₀]; have := Real.log_pos hMδ; positivity
  have hεδ : 0 < ε * δ := mul_pos hε0 hδ0
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.log (128 * (S₀ + 1) / (ε * δ)) := ⟨_, rfl⟩
  have hexpr : Real.exp (-r) = ε * δ / (128 * (S₀ + 1)) := by
    rw [hr, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  have hr0 : 0 ≤ r := by
    rw [hr]
    apply Real.log_nonneg
    rw [le_div_iff₀ hεδ]
    have : ε * δ ≤ 1 := by nlinarith only [hε0, hε1, hδ0, hδ1]
    nlinarith only [this, hS₀0]
  obtain ⟨N', hN'⟩ : ∃ N' : ℕ, N' = ⌈max (max (4096 * (m:ℝ) * (K + 1) / δ ^ 2) r)
      (Real.log (Real.log ((M:ℝ) + 1) / (ε * δ)))⌉₊ + 1 := ⟨_, rfl⟩
  have hN'ge : max (max (4096 * (m:ℝ) * (K + 1) / δ ^ 2) r)
      (Real.log (Real.log ((M:ℝ) + 1) / (ε * δ))) + 1 ≤ N' := by
    rw [hN']; push_cast
    linarith [Nat.le_ceil (max (max (4096 * (m:ℝ) * (K + 1) / δ ^ 2) r)
      (Real.log (Real.log ((M:ℝ) + 1) / (ε * δ))))]
  have hmax1 := le_max_left (max (4096 * (m:ℝ) * (K + 1) / δ ^ 2) r)
      (Real.log (Real.log ((M:ℝ) + 1) / (ε * δ)))
  have hmax2 := le_max_right (max (4096 * (m:ℝ) * (K + 1) / δ ^ 2) r)
      (Real.log (Real.log ((M:ℝ) + 1) / (ε * δ)))
  have hmax3 := le_max_left (4096 * (m:ℝ) * (K + 1) / δ ^ 2) r
  have hmax4 := le_max_right (4096 * (m:ℝ) * (K + 1) / δ ^ 2) r
  have hN'Q : 4096 * (m:ℝ) * (K + 1) / δ ^ 2 + 1 ≤ N' := by linarith
  have hN'r : r + 1 ≤ N' := by linarith
  have hN'l : Real.log (Real.log ((M:ℝ) + 1) / (ε * δ)) + 1 ≤ N' := by linarith
  have hN'0 : (0:ℝ) ≤ N' := Nat.cast_nonneg N'
  refine ⟨6 * N', ?_, ?_⟩
  · push_cast; linarith
  obtain ⟨hLK, hmK⟩ := param_L N' m K δ hm0 hδ0 hδ1 hN'Q
  obtain ⟨L, hL⟩ : ∃ L, L = 2 ^ (6 * N') / m := ⟨_, rfl⟩
  rw [← hL] at hLK
  obtain ⟨bin, hbin⟩ : ∃ bin, bin = mkBin (6 * N') m hm0 := ⟨_, rfl⟩
  have hBl : ∀ ℓ : Fin m, (L : ℝ) ≤ ((Finset.univ.filter (fun b => bin b = ℓ)).card : ℝ) := by
    intro ℓ; rw [hL, hbin]; exact_mod_cast mkBin_card_ge (6 * N') m hm0 ℓ
  -- the observable family
  obtain ⟨Fam, hFam⟩ : ∃ Fam, Fam = (Finset.univ : Finset (Finset (Fin m))).filter
      (fun s => (⟨0, hm0⟩ : Fin m) ∈ s ∧ s ≠ Finset.univ) := ⟨_, rfl⟩
  have hFamM : Fam.card ≤ M := by
    subst hm; rw [hFam]; exact fam_card_le k M hkM
  obtain ⟨g, hg⟩ : ∃ g : Fin M → Finset (Fin m), g = fun i =>
      if h : i.val < Fam.card then (Fam.equivFin.symm ⟨i.val, h⟩).val else ∅ := ⟨_, rfl⟩
  have hcov : ∀ s : Finset (Fin m), (⟨0, hm0⟩ : Fin m) ∈ s → s ≠ Finset.univ → ∃ i, g i = s := by
    intro s h0 hu
    have hs : s ∈ Fam := by rw [hFam]; simp [h0, hu]
    refine ⟨⟨(Fam.equivFin ⟨s, hs⟩).val, lt_of_lt_of_le (Fam.equivFin ⟨s, hs⟩).isLt hFamM⟩, ?_⟩
    rw [hg]
    simp only [dif_pos (Fam.equivFin ⟨s, hs⟩).isLt]
    simp
  obtain ⟨O, hO⟩ : ∃ O : Fin M → Matrix (Fin (6 * N') → Bool) (Fin (6 * N') → Bool) ℂ,
      O = fun i => diagonal (fun b => (((if bin b ∈ g i then (1:ℝ) else -1) : ℝ) : ℂ)) := ⟨_, rfl⟩
  refine ⟨O, ?_, ?_⟩
  · intro i
    rw [hO]
    constructor
    · apply isHermitian_diagonal_of_self_adjoint
      ext b
      simp
    · apply opNorm_diag_le
      intro b
      split_ifs <;> simp
  have hlog2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hlog2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.log 2 * (6 * N' : ℕ) + r, by positivity, ?_, ?_⟩
  · push_cast; nlinarith only [hlog2, hN'r, hr0, hN'0]
  obtain ⟨𝓗, h𝓗⟩ : ∃ 𝓗 : Set ((Fin (6 * N') → Bool) → Bool),
      𝓗 = {f | (Finset.univ.filter (fun b => f b = false)).card = K} := ⟨_, rfl⟩
  have hK2n : K ≤ 2 ^ (6 * N') := by
    have hmR1 : (1:ℝ) ≤ m := by exact_mod_cast hm0
    have hK0 : (0:ℝ) ≤ K := Nat.cast_nonneg K
    have h1 : ((K:ℕ):ℝ) ≤ ((2 ^ (6 * N') : ℕ) : ℝ) := by nlinarith only [hmK, hmR1, hK0]
    exact_mod_cast h1
  refine ⟨𝓗, ?_, ?_⟩
  · obtain ⟨I, _, hI⟩ := Finset.exists_subset_card_eq
      (show K ≤ (Finset.univ : Finset (Fin (6 * N') → Bool)).card by simp; exact hK2n)
    refine ⟨fI I, ?_⟩
    rw [h𝓗]
    show (Finset.univ.filter (fun b => fI I b = false)).card = K
    rw [zeros_fI, hI]
  intro S T W _ _ alg hT hsucc
  by_contra hcon
  push_neg at hcon
  have hSS₀ : (S:ℝ) < S₀ := by rw [hS₀]; linarith
  have hT4 : (T:ℝ) ≤ (4:ℝ) ^ N' := by
    have : (2:ℝ) ^ (((6 * N' : ℕ) : ℝ) / 3) = (4:ℝ) ^ N' := by
      rw [show ((6 * N' : ℕ) : ℝ) / 3 = ((2 * N' : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        pow_mul]; norm_num
    rw [← this]; exact hT
  obtain ⟨hKL, hTη⟩ := param_eta N' K L T δ hδ0 hLK hT4
  have hexp_small : Real.exp (-r) ≤ ε / 8 := by
    rw [hexpr, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hε0, hδ0, hδ1, hS₀0]
  have hε₁0 : 0 ≤ ε + 2 * Real.exp (-r) := by positivity
  have hε₁ε' : ε + 2 * Real.exp (-r) ≤ 5 * ε / 4 := by linarith
  have hS2 : 2 * (S:ℝ) * Real.exp (-r) ≤ δ / 8 := by
    rw [hexpr]
    have hS0 : (0:ℝ) ≤ S := Nat.cast_nonneg S
    rw [show 2 * (S:ℝ) * (ε * δ / (128 * (S₀ + 1))) = (S / (S₀ + 1)) * (ε * δ / 64) by
      field_simp; ring]
    have h1 : (S:ℝ) / (S₀ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have h2 : ε * δ / 64 ≤ δ / 8 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith only [hε0, hε1, hδ0]
    calc (S:ℝ) / (S₀ + 1) * (ε * δ / 64) ≤ 1 * (δ / 8) :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ = δ / 8 := one_mul _
  have hsucc' : ∀ cnt : Fin m → ℕ, ∑ i, cnt i = K →
      1 - 5 * δ / 4 ≤ algSuccess (subsetProb K bin cnt) (algC alg g (ε + 2 * Real.exp (-r)))
        {v | tvDist v (fun i => (cnt i : ℝ) / K) ≤ 5 * ε / 4} := by
    intro cnt hcnt
    have hsucc2 : ∀ f : (Fin (6 * N') → Bool) → Bool,
        (Finset.univ.filter (fun b => f b = false)).card = K →
        1 - δ ≤ sqSuccess alg (Real.log 2 * (6 * N' : ℕ) + r) O f ε := by
      intro f hf
      apply hsucc
      rw [h𝓗]; exact hf
    exact succ_lemma alg hm0 bin K hK1 L hBl hKL g hcov O (fun i => by rw [hO]) _ r ε δ (5 * ε / 4)
      le_rfl hε₁0 hε₁ε' hsucc2 hS2 hTη cnt hcnt
  have hε'0 : 0 < 5 * ε / 4 := by positivity
  have hε'1 : 5 * ε / 4 ≤ 1 / 8 := by linarith
  have hδ'0 : 0 < 5 * δ / 4 := by positivity
  have hδ'1 : 5 * δ / 4 ≤ 1 / 8 := by linarith
  have hnbound : Real.logb 2 ((m:ℝ) * K) ≤ (6 * N' : ℕ) := by
    have hpos : (0:ℝ) < (m:ℝ) * K := by
      have : (0:ℝ) < K := by exact_mod_cast hK1
      have : (0:ℝ) < m := by exact_mod_cast hm0
      positivity
    calc Real.logb 2 ((m:ℝ) * K) ≤ Real.logb 2 ((2 ^ (6 * N') : ℕ) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hmK
      _ = (6 * N' : ℕ) := by
          have h22 : Real.logb 2 ((2:ℕ):ℝ) = 1 := by
            rw [Nat.cast_ofNat]; exact Real.logb_self_eq_one (by norm_num)
          rw [Nat.cast_pow, Real.logb_pow, h22, mul_one]
  have hbal : IsBalancedBins bin := by rw [hbin]; exact mkBin_balanced (6 * N') m hm0
  have hfinal := hcor (5 * ε / 4) (5 * δ / 4) m K (6 * N') bin hε'0 hε'1 hδ'0 hδ'1 hm2 hKbound
    hnbound hbal S (algC alg g (ε + 2 * Real.exp (-r))) (algC_prob alg g _) hsucc'
  have hMm : M < 2 ^ m := by rw [hm]; omega
  have hpf := param_final c₀ ε δ M m hc₀ hε0 hδ0 hδ1 hM hMm
  rw [← hS₀] at hpf
  linarith
