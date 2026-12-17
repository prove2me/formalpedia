-- Prove2me | solution 1 for IncompatRoI.eq_E1_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:37:28.063489+00:00
-- url     : https://prove2.me/submissions/b708963d-c7af-4699-9378-de51f8651aa7

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness
import Theorems.hex_f3.hex_ef.Thm_WildeQIT_DiamondDist_property_9_1_6

open scoped Matrix ComplexOrder MatrixOrder Kronecker

open IncompatRoI

private lemma normE_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

private lemma norm_dot_le {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    ‖star v ⬝ᵥ w‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ * ‖(WithLp.toLp 2 w : EuclideanSpace ℂ ι)‖ := by
  have := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 v : EuclideanSpace ℂ ι) (WithLp.toLp 2 w)
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  simpa [dotProduct_comm] using this

/-- `|Tr(K ρ)| ≤ c Tr ρ` for `ρ = B† B` when `K` is bounded by `c` on vectors. -/
private lemma norm_trace_mul_le {ι : Type} [Fintype ι] [DecidableEq ι] (K B : Matrix ι ι ℂ) (c : ℝ)
    (hK : ∀ v : ι → ℂ, ‖(WithLp.toLp 2 (K *ᵥ v) : EuclideanSpace ℂ ι)‖ ≤
      c * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖) :
    ‖(K * (Bᴴ * B)).trace‖ ≤ c * ((Bᴴ * B).trace).re := by
  set col : ι → ι → ℂ := fun i l => star (B i l) with hcol
  have htr : (K * (Bᴴ * B)).trace = ∑ i, star (col i) ⬝ᵥ (K *ᵥ col i) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, hcol,
      Matrix.conjTranspose_apply, Pi.star_apply, star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hre : ((Bᴴ * B).trace).re = ∑ i, ‖(WithLp.toLp 2 (col i) : EuclideanSpace ℂ ι)‖ ^ 2 := by
    simp only [normE_sq, hcol, norm_star, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [htr, hre, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_dot_le _ _).trans ?_
  have := hK (col i)
  have h0 := norm_nonneg (WithLp.toLp 2 (col i) : EuclideanSpace ℂ ι)
  nlinarith

private lemma opNorm_mulVec_le {A : Type} [Fintype A] [DecidableEq A] (D : Matrix A A ℂ)
    (h : A → ℂ) :
    ‖(WithLp.toLp 2 (D *ᵥ h) : EuclideanSpace ℂ A)‖ ≤
      opNorm D * ‖(WithLp.toLp 2 h : EuclideanSpace ℂ A)‖ := by
  have := (Matrix.toEuclideanCLM (n := A) (𝕜 := ℂ) D).le_opNorm (WithLp.toLp 2 h)
  rw [Matrix.toEuclideanCLM_toLp] at this
  exact this

/-- `‖(D ⊗ W) v‖ ≤ ‖D‖ ‖v‖` when `W` is a contraction. -/
private lemma kron_bound {A R : Type} [Fintype A] [DecidableEq A] [Fintype R]
    (D : Matrix A A ℂ) (W : Matrix R R ℂ)
    (hW : ∀ z : R → ℂ, ‖(WithLp.toLp 2 (W *ᵥ z) : EuclideanSpace ℂ R)‖ ≤
      ‖(WithLp.toLp 2 z : EuclideanSpace ℂ R)‖)
    (v : A × R → ℂ) :
    ‖(WithLp.toLp 2 ((D ⊗ₖ W) *ᵥ v) : EuclideanSpace ℂ (A × R))‖ ≤
      opNorm D * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (A × R))‖ := by
  -- g a' = W (v (a', ·))
  set g : A → R → ℂ := fun a' => W *ᵥ (fun r => v (a', r)) with hg
  have hD0 : 0 ≤ opNorm D := norm_nonneg _
  have hentry : ∀ a r', ((D ⊗ₖ W) *ᵥ v) (a, r') = (D *ᵥ (fun a' => g a' r')) a := by
    intro a r'
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, hg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have hsq : ‖(WithLp.toLp 2 ((D ⊗ₖ W) *ᵥ v) : EuclideanSpace ℂ (A × R))‖ ^ 2 ≤
      (opNorm D * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (A × R))‖) ^ 2 := by
    rw [normE_sq, mul_pow, normE_sq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [hentry]
    rw [Finset.sum_comm]
    -- per r'
    have h1 : ∀ r', ∑ a, ‖(D *ᵥ (fun a' => g a' r')) a‖ ^ 2 ≤
        opNorm D ^ 2 * ∑ a', ‖g a' r'‖ ^ 2 := by
      intro r'
      have := opNorm_mulVec_le D (fun a' => g a' r')
      rw [← normE_sq, ← normE_sq, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have h2 : ∀ a', ∑ r', ‖g a' r'‖ ^ 2 ≤ ∑ r, ‖v (a', r)‖ ^ 2 := by
      intro a'
      have := hW (fun r => v (a', r))
      rw [← normE_sq, ← normE_sq (fun r => v (a', r))]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    calc ∑ r', ∑ a, ‖(D *ᵥ (fun a' => g a' r')) a‖ ^ 2
        ≤ ∑ r', opNorm D ^ 2 * ∑ a', ‖g a' r'‖ ^ 2 := Finset.sum_le_sum fun r' _ => h1 r'
      _ = opNorm D ^ 2 * ∑ a', ∑ r', ‖g a' r'‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ opNorm D ^ 2 * ∑ a', ∑ r, ‖v (a', r)‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a' _ => h2 a') (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp hsq

private lemma normE_sq_eq_re {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [normE_sq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.mul_re]

private lemma unitary_norm {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ‖(WithLp.toLp 2 (U *ᵥ v) : EuclideanSpace ℂ ι)‖ = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ := by
  have h : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, (Matrix.mem_unitaryGroup_iff').mp hU, Matrix.vecMul_one]
  have h2 : ‖(WithLp.toLp 2 (U *ᵥ v) : EuclideanSpace ℂ ι)‖ ^ 2 =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := by
    rw [normE_sq_eq_re, normE_sq_eq_re, h]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

private lemma block_contraction {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    (U : Matrix (X × R) (X × R) ℂ) (hU : U ∈ Matrix.unitaryGroup (X × R) ℂ) (x : X)
    (z : R → ℂ) :
    ‖(WithLp.toLp 2 ((Matrix.of fun r' r => U (x, r') (x, r)) *ᵥ z) : EuclideanSpace ℂ R)‖ ≤
      ‖(WithLp.toLp 2 z : EuclideanSpace ℂ R)‖ := by
  set Z : X × R → ℂ := fun p => if p.1 = x then z p.2 else 0 with hZ
  have hUZ : ∀ r', (U *ᵥ Z) (x, r') = ((Matrix.of fun r' r => U (x, r') (x, r)) *ᵥ z) r' := by
    intro r'
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hZ, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hZn : ‖(WithLp.toLp 2 Z : EuclideanSpace ℂ (X × R))‖ ^ 2 =
      ‖(WithLp.toLp 2 z : EuclideanSpace ℂ R)‖ ^ 2 := by
    rw [normE_sq, normE_sq, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · simp [hZ]
    · intro b _ hb; simp [hZ, hb]
    · simp
  have hsq : ‖(WithLp.toLp 2 ((Matrix.of fun r' r => U (x, r') (x, r)) *ᵥ z) : EuclideanSpace ℂ R)‖ ^ 2
      ≤ ‖(WithLp.toLp 2 z : EuclideanSpace ℂ R)‖ ^ 2 := by
    rw [← hZn, ← unitary_norm U hU Z, normE_sq, normE_sq, Fintype.sum_prod_type]
    simp only [← hUZ]
    exact Finset.single_le_sum (f := fun x' => ∑ r, ‖(U *ᵥ Z) (x', r)‖ ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => by positivity) (Finset.mem_univ x)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp hsq

private lemma measChannel_apply {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (E : X → Matrix A A ℂ) (N : Matrix A A ℂ) (y y' : X) :
    measChannel E N y y' = if y = y' then (E y * N).trace else 0 := by
  unfold measChannel
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smulRight_apply, LinearMap.comp_apply,
    Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : y = y'
  · subst h; simp
  · simp only [h, if_false]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact h rfl

private lemma trace_formula {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (E G : X → Matrix A A ℂ) (k : ℕ) (ρ : Matrix (A × Fin k) (A × Fin k) ℂ)
    (U : Matrix (X × Fin k) (X × Fin k) ℂ) :
    (ampliate (Fin k) (measChannel E - measChannel G) ρ * U).trace =
      ∑ x, (((E x - G x) ⊗ₖ (Matrix.of fun r' r => U (x, r') (x, r))) * ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ampliate, Matrix.of_apply,
    LinearMap.sub_apply, Matrix.sub_apply, measChannel_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  -- eliminate the second outcome index
  have hstep : ∀ r : Fin k, (∑ x2 : X, ∑ r' : Fin k,
      ((if x = x2 then ∑ a, ∑ a', E x a a' * ρ (a', r) (a, r') else 0) -
        if x = x2 then ∑ a, ∑ a', G x a a' * ρ (a', r) (a, r') else 0) * U (x2, r') (x, r)) =
      ∑ r' : Fin k, ∑ a, ∑ a', (E x a a' - G x a a') * U (x, r') (x, r) * ρ (a', r) (a, r') := by
    intro r
    rw [Finset.sum_eq_single x]
    · simp only [if_true]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ => ?_
      ring
    · intro b _ hb
      have : x ≠ b := fun h => hb h.symm
      simp [this]
    · simp
  rw [Finset.sum_congr rfl fun r _ => hstep r]
  -- reorder the sums: (r, r', a, a') → (a, r', a', r)
  calc ∑ r : Fin k, ∑ r' : Fin k, ∑ a, ∑ a', (E x a a' - G x a a') * U (x, r') (x, r) * ρ (a', r) (a, r')
      = ∑ r : Fin k, ∑ a, ∑ r' : Fin k, ∑ a', (E x a a' - G x a a') * U (x, r') (x, r) * ρ (a', r) (a, r') := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ r : Fin k, ∑ r' : Fin k, ∑ a', (E x a a' - G x a a') * U (x, r') (x, r) * ρ (a', r) (a, r') := by
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ r' : Fin k, ∑ r : Fin k, ∑ a', (E x a a' - G x a a') * U (x, r') (x, r) * ρ (a', r) (a, r') := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ a, ∑ r' : Fin k, ∑ a', ∑ r : Fin k, (E x a a' - G x a a') * U (x, r') (x, r) * ρ (a', r) (a, r') := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r' _ => ?_
        rw [Finset.sum_comm]

theorem solution {A X : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype X] [DecidableEq X] (E G : X → Matrix A A ℂ) (hE : IsPOVM E) (hG : IsPOVM G) :
    diamondNorm (measChannel E - measChannel G) ≤ ∑ x, opNorm (E x - G x) := by
  unfold diamondNorm
  apply Real.sSup_le
  · rintro t ⟨k, ρ, hρ, rfl⟩
    obtain ⟨U, hU, hUeq⟩ := (WildeQIT.DiamondDist.property_9_1_6
      (ampliate (Fin k) (measChannel E - measChannel G) ρ)).1
    rw [hUeq, trace_formula]
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
    have hB' : ρ = Bᴴ * B := hB
    have htr : ((Bᴴ * B).trace).re = 1 := by rw [← hB', hρ.2]; simp
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [hB']
    have h := norm_trace_mul_le ((E x - G x) ⊗ₖ (Matrix.of fun r' r => U (x, r') (x, r))) B
      (opNorm (E x - G x))
      (kron_bound (E x - G x) _ (block_contraction U hU x))
    rwa [htr, mul_one] at h
  · exact Finset.sum_nonneg fun x _ => norm_nonneg _
