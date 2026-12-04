-- Prove2me | solution 1 for InvariantEKF.lie_chart_bch_update
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-03T19:27:42.438669+00:00
-- url     : https://prove2.me/submissions/6ebacdfc-a09f-45e1-9e1c-9222995140e3

import Mathlib
import Definitions.hex_68.hex_7e.Def_InvariantEKF_Basic

open MeasureTheory Matrix Filter Topology

noncomputable section

namespace LieChartProof

open InvariantEKF

/-! ### Continuous algebra isomorphism `Matrix (Fin N) (Fin N) ℝ ≃ (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)` -/

abbrev MatOp (N : ℕ) := (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)

def toOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : MatOp N :=
  A.mulVecLin.toContinuousLinearMap

def ofOp {N : ℕ} (T : MatOp N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => T (Pi.single j 1) i

lemma toOp_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) :
    toOp A v = A *ᵥ v := rfl

lemma ofOp_toOp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : ofOp (toOp A) = A := by
  ext i j
  simp [ofOp, toOp, Matrix.mulVec, dotProduct, Pi.single_apply]

lemma toOp_ofOp {N : ℕ} (T : MatOp N) : toOp (ofOp T) = T := by
  ext v i
  have hv : v = ∑ j : Fin N, v j • (Pi.single j 1 : Fin N → ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [toOp_apply, mulVec, dotProduct, ofOp, Matrix.of_apply, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1; ext j; ring

lemma toOp_zero {N : ℕ} : toOp (0 : Matrix (Fin N) (Fin N) ℝ) = 0 := by
  ext v i; simp [toOp_apply]

lemma toOp_one {N : ℕ} : toOp (1 : Matrix (Fin N) (Fin N) ℝ) = 1 := by
  ext v i; simp [toOp_apply]

lemma toOp_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : toOp (A + B) = toOp A + toOp B := by
  ext v i; simp [toOp_apply, add_mulVec]

lemma toOp_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : toOp (A - B) = toOp A - toOp B := by
  ext v i; simp [toOp_apply, sub_mulVec]

lemma toOp_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : toOp (-A) = -toOp A := by
  ext v i; simp [toOp_apply, neg_mulVec]

lemma toOp_smul {N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin N) ℝ) : toOp (c • A) = c • toOp A := by
  ext v i; simp [toOp_apply, smul_mulVec]

lemma toOp_mul {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ) : toOp (A * B) = toOp A * toOp B := by
  ext v i; simp [toOp_apply, mulVec_mulVec]

lemma toOp_pow {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (n : ℕ) : toOp (A ^ n) = (toOp A) ^ n := by
  induction n with
  | zero => exact toOp_one
  | succ n ih => rw [pow_succ, pow_succ, toOp_mul, ih]

lemma toOp_injective {N : ℕ} : Function.Injective (toOp (N := N)) :=
  Function.LeftInverse.injective ofOp_toOp

def toOpLinearEquiv (N : ℕ) : Matrix (Fin N) (Fin N) ℝ ≃ₗ[ℝ] MatOp N where
  toFun := toOp
  invFun := ofOp
  left_inv := ofOp_toOp
  right_inv := toOp_ofOp
  map_add' := toOp_add
  map_smul' := toOp_smul

lemma continuous_ofOp {N : ℕ} : Continuous (ofOp (N := N)) :=
  (toOpLinearEquiv N).toContinuousLinearEquiv.symm.continuous

lemma continuous_toOp {N : ℕ} : Continuous (toOp (N := N)) :=
  (toOpLinearEquiv N).toContinuousLinearEquiv.continuous

lemma ofOp_add {N : ℕ} (S T : MatOp N) : ofOp (S + T) = ofOp S + ofOp T :=
  (toOpLinearEquiv N).symm.map_add S T

lemma ofOp_smul {N : ℕ} (c : ℝ) (T : MatOp N) : ofOp (c • T) = c • ofOp T :=
  (toOpLinearEquiv N).symm.map_smul c T

lemma ofOp_mul {N : ℕ} (S T : MatOp N) : ofOp (S * T) = ofOp S * ofOp T :=
  toOp_injective (by rw [toOp_ofOp, toOp_mul, toOp_ofOp, toOp_ofOp])

lemma ofOp_one {N : ℕ} : ofOp (1 : MatOp N) = 1 :=
  toOp_injective (by rw [toOp_ofOp, toOp_one])

lemma ofOp_pow {N : ℕ} (T : MatOp N) (n : ℕ) : ofOp (T ^ n) = (ofOp T) ^ n :=
  toOp_injective (by rw [toOp_ofOp, toOp_pow, toOp_ofOp])

/-- `toOp` intertwines `NormedSpace.exp` on `Matrix` and on `MatOp`! -/
lemma toOp_exp {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    toOp (NormedSpace.exp X) = NormedSpace.exp (toOp X) := by
  let : NormedAlgebra ℚ (MatOp N) := NormedAlgebra.restrictScalars ℚ ℝ (MatOp N)
  have h1 : HasSum (fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • (toOp X) ^ n) (NormedSpace.exp (toOp X)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (toOp X)
  have h2 : HasSum (fun n : ℕ => ofOp (((Nat.factorial n : ℚ)⁻¹) • (toOp X) ^ n))
      (ofOp (NormedSpace.exp (toOp X))) :=
    h1.map (toOpLinearEquiv N).symm.toAddMonoidHom continuous_ofOp
  have hterm : (fun n : ℕ => ofOp (((Nat.factorial n : ℚ)⁻¹) • (toOp X) ^ n)) =
      fun n : ℕ => ((Nat.factorial n : ℚ)⁻¹) • X ^ n := by
    ext n
    have hq : ∀ (q : ℚ) (T : MatOp N), ofOp (q • T) = q • ofOp T := fun q T => by
      have h1 : q • T = (q : ℝ) • T := by rw [Rat.cast_smul_eq_qsmul]
      have h2 : q • ofOp T = (q : ℝ) • ofOp T := by rw [Rat.cast_smul_eq_qsmul]
      rw [h1, h2, ofOp_smul]
    rw [hq, ofOp_pow, ofOp_toOp]
  rw [hterm] at h2
  have hexp_eq : NormedSpace.exp X = ∑' n : ℕ, ((Nat.factorial n : ℚ)⁻¹) • X ^ n :=
    congr_fun NormedSpace.exp_eq_tsum_rat X
  have hof : NormedSpace.exp X = ofOp (NormedSpace.exp (toOp X)) := by
    rw [hexp_eq, h2.tsum_eq]
  rw [hof, toOp_ofOp]

/-! ### Norm Equivalence between `frob A` and `‖toOp A‖` -/

lemma frob_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : 0 ≤ frob A :=
  Real.sqrt_nonneg _

lemma frob_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    (frob A) ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma frob_eq_zero {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℝ} :
    frob A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hsq : ∑ i, ∑ j, A i j ^ 2 = 0 := by rw [← frob_sq, h]; ring
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      Finset.sum_nonneg fun j' _ => sq_nonneg (A i' j')).mp hsq i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
      sq_nonneg (A i j')).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl; simp [frob]

lemma frob_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    frob (c • A) = |c| * frob A := by
  unfold frob
  have h : ∑ i : m, ∑ j : n, (c • A) i j ^ 2 = c ^ 2 * ∑ i : m, ∑ j : n, A i j ^ 2 := by
    rw [Finset.mul_sum]; congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j
    simp [Matrix.smul_apply, mul_pow]
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma continuous_frob_ofOp {N : ℕ} : Continuous (fun T : MatOp N => frob (ofOp T)) := by
  have hf : Continuous (frob : Matrix (Fin N) (Fin N) ℝ → ℝ) := by
    unfold frob
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ((continuous_apply j).comp (continuous_apply i)).pow 2)
  exact hf.comp continuous_ofOp

lemma frob_equiv_opNorm {N : ℕ} :
    ∃ c1 c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧
      ∀ A : Matrix (Fin N) (Fin N) ℝ, c1 * ‖toOp A‖ ≤ frob A ∧ frob A ≤ c2 * ‖toOp A‖ := by
  by_cases hN : N = 0
  · subst hN
    refine ⟨1, 1, one_pos, one_pos, fun A => ?_⟩
    have hA : A = 0 := Subsingleton.elim A 0
    subst hA; simp [frob, toOp_zero]
  · set S := Metric.sphere (0 : MatOp N) 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      have h1ne : (1 : MatOp N) ≠ 0 := by
        intro h0
        have := congr_fun (congr_arg (fun T : MatOp N => T (Pi.single ⟨0, Nat.pos_of_ne_zero hN⟩ 1)) h0)
          ⟨0, Nat.pos_of_ne_zero hN⟩
        simp at this
      have hn : ‖(1 : MatOp N)‖ ≠ 0 := norm_ne_zero_iff.mpr h1ne
      refine ⟨‖(1 : MatOp N)‖⁻¹ • (1 : MatOp N), ?_⟩
      simp [S, norm_smul, inv_mul_cancel₀ hn]
    obtain ⟨Tmin, hTmin_S, hTmin_le⟩ := hS_comp.exists_isMinOn hS_ne continuous_frob_ofOp.continuousOn
    obtain ⟨Tmax, hTmax_S, hTmax_ge⟩ := hS_comp.exists_isMaxOn hS_ne continuous_frob_ofOp.continuousOn
    have hTmin_ne : ofOp Tmin ≠ 0 := fun h0 => by
      have : Tmin = 0 := by rw [← toOp_ofOp Tmin, h0, toOp_zero]
      simp [S, this] at hTmin_S
    have hTmax_ne : ofOp Tmax ≠ 0 := fun h0 => by
      have : Tmax = 0 := by rw [← toOp_ofOp Tmax, h0, toOp_zero]
      simp [S, this] at hTmax_S
    have hc1 : 0 < frob (ofOp Tmin) :=
      lt_of_le_of_ne (frob_nonneg _) (Ne.symm (mt frob_eq_zero.mp hTmin_ne))
    have hc2 : 0 < frob (ofOp Tmax) :=
      lt_of_le_of_ne (frob_nonneg _) (Ne.symm (mt frob_eq_zero.mp hTmax_ne))
    refine ⟨frob (ofOp Tmin), frob (ofOp Tmax), hc1, hc2, fun A => ?_⟩
    by_cases hA : A = 0
    · subst hA; simp [frob, toOp_zero]
    · have hTA_ne : toOp A ≠ 0 := fun h0 => hA (toOp_injective (by rwa [toOp_zero]))
      have hn : 0 < ‖toOp A‖ := norm_pos_iff.mpr hTA_ne
      have hu : ‖toOp A‖⁻¹ • toOp A ∈ S := by simp [S, norm_smul, inv_mul_cancel₀ (ne_of_gt hn)]
      have h1 : frob (ofOp Tmin) ≤ frob (ofOp (‖toOp A‖⁻¹ • toOp A)) := hTmin_le hu
      have h2 : frob (ofOp (‖toOp A‖⁻¹ • toOp A)) ≤ frob (ofOp Tmax) := hTmax_ge hu
      rw [ofOp_smul, ofOp_toOp, frob_smul, abs_of_pos (inv_pos.mpr hn)] at h1 h2
      constructor
      · have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hn)
        have hcan : ‖toOp A‖⁻¹ * frob A * ‖toOp A‖ = frob A := by field_simp [ne_of_gt hn]
        linarith
      · have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt hn)
        have hcan : ‖toOp A‖⁻¹ * frob A * ‖toOp A‖ = frob A := by field_simp [ne_of_gt hn]
        linarith

/-! ### Linear & Quadratic Remainder Bounds from `DifferentiableAt` / `ContDiffAt 2` -/

lemma differentiableAt_linear_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : DifferentiableAt ℝ g 0) (hg0 : g 0 = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x : E, ‖x‖ < r → ‖g x‖ ≤ C * ‖x‖ := by
  have hfd := hg.hasFDerivAt
  have ho := hfd.isLittleO.bound (show (0 : ℝ) < 1 from one_pos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp ho
  refine ⟨r, ‖fderiv ℝ g 0‖ + 1, hr, by positivity, fun x hx => ?_⟩
  have hmem : x ∈ Metric.ball (0 : E) r := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hsub := hball x hmem
  simp only [sub_zero, hg0, one_mul] at hsub
  calc ‖g x‖ = ‖(g x - fderiv ℝ g 0 x) + fderiv ℝ g 0 x‖ := by congr 1; abel
    _ ≤ ‖g x - fderiv ℝ g 0 x‖ + ‖fderiv ℝ g 0 x‖ := norm_add_le _ _
    _ ≤ ‖x‖ + ‖fderiv ℝ g 0‖ * ‖x‖ := add_le_add hsub (ContinuousLinearMap.le_opNorm _ x)
    _ = (‖fderiv ℝ g 0‖ + 1) * ‖x‖ := by ring

lemma contDiffAt_two_quadratic_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0) (hg' : HasFDerivAt g (0 : E →L[ℝ] F) 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x : E, ‖x‖ < r → ‖g x‖ ≤ C * ‖x‖ ^ 2 := by
  have hfd_c1 : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hg.fderiv_right (m := 1) (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ g) 0 := hfd_c1.differentiableAt (by norm_num)
  have hfd0 : fderiv ℝ g 0 = 0 := hg'.fderiv
  obtain ⟨r1, C, hr1, hC, hlin⟩ := differentiableAt_linear_bound hfd_diff hfd0
  have hev_diff : ∀ᶠ y in 𝓝 (0 : E), DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy =>
      hy.differentiableAt (by norm_num)
  obtain ⟨r2, hr2, hdiff_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_diff
  refine ⟨min r1 r2, C, lt_min hr1 hr2, hC, fun x hx => ?_⟩
  have hsub_ball : Metric.closedBall (0 : E) ‖x‖ ⊆ Metric.ball (0 : E) (min r1 r2) := fun y hy => by
    simp only [Metric.mem_closedBall, Metric.mem_ball, dist_zero_right] at hy ⊢
    exact lt_of_le_of_lt hy hx
  have hbound : ‖g x - g 0‖ ≤ (C * ‖x‖) * ‖x - 0‖ :=
    (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => hdiff_ball y (Metric.ball_subset_ball (min_le_right r1 r2) (hsub_ball hy)))
      (fun y hy =>
        have hy_r1 : ‖y‖ < r1 := lt_of_le_of_lt (by simpa [Metric.mem_closedBall] using hy)
          (lt_of_lt_of_le hx (min_le_left r1 r2))
        have hy_le : ‖y‖ ≤ ‖x‖ := by simpa [Metric.mem_closedBall] using hy
        le_trans (hlin y hy_r1) (mul_le_mul_of_nonneg_left hy_le (le_of_lt hC)))
      (by simp) (by simp)
  simpa [hg0, sq, mul_assoc] using hbound

/-! ### Exponential Algebraic Helpers -/

lemma exp_mul_exp_neg {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  let : NormedAlgebra ℚ (MatOp N) := NormedAlgebra.restrictScalars ℚ ℝ (MatOp N)
  apply toOp_injective
  rw [toOp_mul, toOp_exp, toOp_exp, toOp_neg, toOp_one,
    ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl (toOp X))), add_neg_cancel,
    NormedSpace.exp_zero]

lemma exp_isUnit_det {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    IsUnit (NormedSpace.exp X).det := by
  have h : (NormedSpace.exp X).det * (NormedSpace.exp (-X)).det = 1 := by
    rw [← det_mul, exp_mul_exp_neg, det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one h)

lemma exp_inv_eq_exp_neg {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) :
    (NormedSpace.exp X)⁻¹ = NormedSpace.exp (-X) :=
  Matrix.inv_eq_right_inv (exp_mul_exp_neg X)

lemma exp_nat_smul {N : ℕ} (X : Matrix (Fin N) (Fin N) ℝ) (n : ℕ) :
    NormedSpace.exp ((n : ℝ) • X) = (NormedSpace.exp X) ^ n := by
  let : NormedAlgebra ℚ (MatOp N) := NormedAlgebra.restrictScalars ℚ ℝ (MatOp N)
  apply toOp_injective
  rw [toOp_exp, toOp_smul, toOp_pow, toOp_exp]
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ n ih =>
    push_cast
    rw [add_smul, one_smul, NormedSpace.exp_add_of_commute, ih, pow_succ]
    exact Commute.smul_left (Commute.refl _) (n : ℝ)

lemma exp_int_smul_mem {N : ℕ} {G : Set (Matrix (Fin N) (Fin N) ℝ)} (hG : IsMatrixLieGroup G)
    {X : Matrix (Fin N) (Fin N) ℝ} (hX : NormedSpace.exp X ∈ G) (m : ℤ) :
    NormedSpace.exp ((m : ℝ) • X) ∈ G := by
  have hpow : ∀ n : ℕ, (NormedSpace.exp X) ^ n ∈ G := fun n => by
    induction n with
    | zero => simpa using hG.1
    | succ n ih => rw [pow_succ]; exact hG.2.2.1 _ ih _ hX
  cases m with
  | ofNat n => simpa [exp_nat_smul] using hpow n
  | negSucc n =>
    have hcast : ((Int.negSucc n : ℤ) : ℝ) • X = -(((n + 1 : ℕ) : ℝ) • X) := by
      push_cast; rw [neg_smul]
    rw [hcast, ← exp_inv_eq_exp_neg, exp_nat_smul]
    exact (hG.2.1 _ (hpow (n + 1))).2

lemma expG_mem {N d : ℕ} {G : Set (Matrix (Fin N) (Fin N) ℝ)}
    {L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ} (hL : IsLieAlgebraCoords G L)
    (ξ : Fin d → ℝ) : expG L ξ ∈ G := by
  simpa [expG, one_smul] using (hL.2 (L ξ)).mp ⟨ξ, rfl⟩ 1

lemma expG_zero {N d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) :
    expG L 0 = 1 := by
  simp [expG, NormedSpace.exp_zero]

lemma expG_inv {N d : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (ξ : Fin d → ℝ) :
    (expG L ξ)⁻¹ = expG L (-ξ) := by
  simp [expG, exp_inv_eq_exp_neg]

lemma clm_one_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) :
    (1 : F →L[ℝ] F).comp f = f := by ext x; rfl

/-! ### Local Exponential Chart and BCH Product Formula (working in `MatOp N`, ZERO diamonds!) -/

private lemma hasStrictFDerivAt_exp_prod_clm {N : ℕ} {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] MatOp N) (B : E₂ →L[ℝ] MatOp N) :
    HasStrictFDerivAt (fun p : E₁ × E₂ => NormedSpace.exp (A p.1) * NormedSpace.exp (B p.2))
      (A.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + B.comp (ContinuousLinearMap.snd ℝ E₁ E₂))
      (0 : E₁ × E₂) := by
  have h1 : HasStrictFDerivAt (fun p : E₁ × E₂ => NormedSpace.exp (A p.1))
      (A.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) (0 : E₁ × E₂) := by
    have hexp0 : HasStrictFDerivAt (NormedSpace.exp : MatOp N → MatOp N)
        (1 : MatOp N →L[ℝ] MatOp N) (A (0 : E₁ × E₂).1) := by
      rw [Prod.fst_zero, map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := MatOp N)
    have hcomp := hexp0.comp (0 : E₁ × E₂) (A.hasStrictFDerivAt.comp (0 : E₁ × E₂) hasStrictFDerivAt_fst)
    rw [clm_one_comp] at hcomp; exact hcomp
  have h2 : HasStrictFDerivAt (fun p : E₁ × E₂ => NormedSpace.exp (B p.2))
      (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) (0 : E₁ × E₂) := by
    have hexp0 : HasStrictFDerivAt (NormedSpace.exp : MatOp N → MatOp N)
        (1 : MatOp N →L[ℝ] MatOp N) (B (0 : E₁ × E₂).2) := by
      rw [Prod.snd_zero, map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := MatOp N)
    have hcomp := hexp0.comp (0 : E₁ × E₂) (B.hasStrictFDerivAt.comp (0 : E₁ × E₂) hasStrictFDerivAt_snd)
    rw [clm_one_comp] at hcomp; exact hcomp
  have hmul0 : HasStrictFDerivAt (fun q : MatOp N × MatOp N => q.1 * q.2)
      ((isBoundedBilinearMap_mul (𝕜 := ℝ) (A := MatOp N)).deriv (1, 1))
      (NormedSpace.exp (A (0 : E₁ × E₂).1), NormedSpace.exp (B (0 : E₁ × E₂).2)) := by
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, NormedSpace.exp_zero]
    exact (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := MatOp N)).hasStrictFDerivAt (1, 1)
  have hmul := hmul0.comp (0 : E₁ × E₂) (h1.prodMk h2)
  have hderiv_eq :
      (A.comp (ContinuousLinearMap.fst ℝ E₁ E₂) + B.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) =
      ((isBoundedBilinearMap_mul (𝕜 := ℝ) (A := MatOp N)).deriv (1, 1)).comp
        ((A.comp (ContinuousLinearMap.fst ℝ E₁ E₂)).prod (B.comp (ContinuousLinearMap.snd ℝ E₁ E₂))) := by
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    simp [add_comm]
  rw [hderiv_eq]; exact hmul

lemma lie_chart_and_bch {N d : ℕ}
    (G : Set (Matrix (Fin N) (Fin N) ℝ)) (hG : IsMatrixLieGroup G)
    (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : IsLieAlgebraCoords G L) :
    (∃ rG Clog Cexp : ℝ, 0 < rG ∧ 0 < Clog ∧ 0 < Cexp ∧
      (∀ η ∈ G, frob (η - 1) < rG → ∃ ξ : Fin d → ℝ, expG L ξ = η ∧ ‖ξ‖ ≤ Clog * frob (η - 1)) ∧
      (∀ ξ : Fin d → ℝ, ‖ξ‖ < 1 → frob (expG L ξ - 1) ≤ Cexp * ‖ξ‖)) ∧
    (∃ rbch Cbch : ℝ, 0 < rbch ∧ 0 < Cbch ∧
      ∀ a b : Fin d → ℝ, ‖a‖ < rbch → ‖b‖ < rbch →
        ∃ c : Fin d → ℝ, expG L c = expG L a * expG L b ∧
          ‖c - (a + b)‖ ≤ Cbch * (‖a‖ + ‖b‖) ^ 2) := by
  obtain ⟨c1, c2, hc1, hc2, hfeq⟩ := frob_equiv_opNorm (N := N)
  set LOp : (Fin d → ℝ) →ₗ[ℝ] MatOp N := (toOpLinearEquiv N).toLinearMap.comp L
  have hLOp_inj : Function.Injective LOp := toOp_injective.comp hL.1
  set gSub : Submodule ℝ (MatOp N) := LinearMap.range LOp
  obtain ⟨pSub, hcompl⟩ := Submodule.exists_isCompl gSub
  let : Module.Free ℝ pSub := Module.Free.of_divisionRing ℝ pSub
  set pDim : ℕ := Module.finrank ℝ pSub
  set bP : Module.Basis (Fin pDim) ℝ pSub := Module.finBasis ℝ pSub
  set POp : (Fin pDim → ℝ) →ₗ[ℝ] MatOp N := pSub.subtype.comp bP.equivFun.symm.toLinearMap
  have hPOp_inj : Function.Injective POp := Subtype.val_injective.comp bP.equivFun.symm.injective
  have hPOp_mem : ∀ y : Fin pDim → ℝ, POp y ∈ pSub := fun y => (bP.equivFun.symm y).2
  set eLin : ((Fin d → ℝ) × (Fin pDim → ℝ)) →ₗ[ℝ] MatOp N :=
    LOp.comp (LinearMap.fst ℝ (Fin d → ℝ) (Fin pDim → ℝ)) +
      POp.comp (LinearMap.snd ℝ (Fin d → ℝ) (Fin pDim → ℝ))
  have heBij : Function.Bijective eLin := by
    constructor
    · intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
      have hsub : LOp (x1 - x2) + POp (y1 - y2) = 0 := by
        simp only [eLin, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply] at h
        rw [map_sub, map_sub]
        calc LOp x1 - LOp x2 + (POp y1 - POp y2) = (LOp x1 + POp y1) - (LOp x2 + POp y2) := by abel
          _ = 0 := sub_eq_zero.mpr h
      have hy_in_g : POp (y1 - y2) ∈ gSub := ⟨-(x1 - x2), by
        rw [map_neg]; exact (eq_neg_of_add_eq_zero_right hsub).symm⟩
      have hy0 : POp (y1 - y2) = 0 :=
        (Submodule.mem_bot ℝ).mp (hcompl.disjoint.le_bot ⟨hy_in_g, hPOp_mem (y1 - y2)⟩)
      have hy_eq : y1 = y2 := sub_eq_zero.mp (hPOp_inj (by simpa using hy0))
      rw [hy0, add_zero] at hsub
      exact Prod.ext (sub_eq_zero.mp (hLOp_inj (by simpa using hsub))) hy_eq
    · intro Z
      have hmem : Z ∈ gSub ⊔ pSub := by rw [hcompl.sup_eq_top]; trivial
      obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨x, rfl⟩ := hX
      refine ⟨(x, bP.equivFun ⟨Y, hY⟩), ?_⟩
      simp [eLin, POp]
  set eLE : ((Fin d → ℝ) × (Fin pDim → ℝ)) ≃ₗ[ℝ] MatOp N := LinearEquiv.ofBijective eLin heBij
  set Lclm : (Fin d → ℝ) →L[ℝ] MatOp N := LOp.toContinuousLinearMap
  set Pclm : (Fin pDim → ℝ) →L[ℝ] MatOp N := POp.toContinuousLinearMap
  have hinv_fst : Continuous (fun Z : MatOp N => (eLE.symm Z).1) :=
    ((LinearMap.fst ℝ (Fin d → ℝ) (Fin pDim → ℝ)).comp eLE.symm.toLinearMap).toContinuousLinearMap.continuous
  have hinv_snd : Continuous (fun Z : MatOp N => (eLE.symm Z).2) :=
    ((LinearMap.snd ℝ (Fin d → ℝ) (Fin pDim → ℝ)).comp eLE.symm.toLinearMap).toContinuousLinearMap.continuous
  set eCLE : ((Fin d → ℝ) × (Fin pDim → ℝ)) ≃L[ℝ] MatOp N :=
    { toLinearEquiv := eLE
      continuous_toFun := (Lclm.continuous.comp continuous_fst).add (Pclm.continuous.comp continuous_snd)
      continuous_invFun := hinv_fst.prodMk hinv_snd }
  set F : ((Fin d → ℝ) × (Fin pDim → ℝ)) → MatOp N :=
    fun p => NormedSpace.exp (Lclm p.1) * NormedSpace.exp (Pclm p.2)
  have hF0 : F (0 : (Fin d → ℝ) × (Fin pDim → ℝ)) = 1 := by simp [F, NormedSpace.exp_zero]
  have hF_strict : HasStrictFDerivAt F (eCLE : ((Fin d → ℝ) × (Fin pDim → ℝ)) →L[ℝ] MatOp N)
      (0 : (Fin d → ℝ) × (Fin pDim → ℝ)) := by
    have hderiv_eq : (eCLE : ((Fin d → ℝ) × (Fin pDim → ℝ)) →L[ℝ] MatOp N) =
        Lclm.comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin pDim → ℝ)) +
        Pclm.comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin pDim → ℝ)) := by
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩; rfl
    rw [hderiv_eq]
    exact hasStrictFDerivAt_exp_prod_clm Lclm Pclm
  have hF_c2 : ContDiffAt ℝ 2 F (0 : (Fin d → ℝ) × (Fin pDim → ℝ)) := by
    have h1 : ContDiffAt ℝ 2 (fun p : (Fin d → ℝ) × (Fin pDim → ℝ) => NormedSpace.exp (Lclm p.1))
        (0 : (Fin d → ℝ) × (Fin pDim → ℝ)) :=
      (NormedSpace.exp_analytic _).contDiffAt.comp (0 : (Fin d → ℝ) × (Fin pDim → ℝ))
        (Lclm.contDiff.contDiffAt.comp (0 : (Fin d → ℝ) × (Fin pDim → ℝ)) contDiffAt_fst)
    have h2 : ContDiffAt ℝ 2 (fun p : (Fin d → ℝ) × (Fin pDim → ℝ) => NormedSpace.exp (Pclm p.2))
        (0 : (Fin d → ℝ) × (Fin pDim → ℝ)) :=
      (NormedSpace.exp_analytic _).contDiffAt.comp (0 : (Fin d → ℝ) × (Fin pDim → ℝ))
        (Pclm.contDiff.contDiffAt.comp (0 : (Fin d → ℝ) × (Fin pDim → ℝ)) contDiffAt_snd)
    exact h1.mul h2
  -- Use ContDiffAt.localInverse directly so Finv is BOTH ContDiffAt 2 and HasStrictFDerivAt!
  set Finv : MatOp N → (Fin d → ℝ) × (Fin pDim → ℝ) := hF_c2.localInverse hF_strict.hasFDerivAt (by norm_num)
  have hFinv_eq_strict : Finv = hF_strict.localInverse F eCLE (0 : (Fin d → ℝ) × (Fin pDim → ℝ)) := rfl
  have hFinv_c2 : ContDiffAt ℝ 2 Finv 1 := by
    simpa [Finv, hF0] using hF_c2.to_localInverse hF_strict.hasFDerivAt (by norm_num)
  have hFinv_strict : HasStrictFDerivAt Finv (eCLE.symm : MatOp N →L[ℝ] (Fin d → ℝ) × (Fin pDim → ℝ)) 1 := by
    simpa [Finv, hFinv_eq_strict, hF0] using hF_strict.to_localInverse
  have hFinv_1 : Finv 1 = 0 := by
    simpa [Finv, hFinv_eq_strict, hF0] using hF_strict.localInverse_apply_image
  have hF_Finv : ∀ᶠ Z in 𝓝 (1 : MatOp N), F (Finv Z) = Z := by
    simpa [Finv, hFinv_eq_strict, hF0] using hF_strict.eventually_right_inverse
  -- Cartan Closed Subgroup Lemma in MatOp N
  have hCartan : ∃ r0 > 0, ∀ η ∈ G, ‖toOp η - 1‖ < r0 →
      F (Finv (toOp η)) = toOp η ∧ (Finv (toOp η)).2 = 0 := by
    obtain ⟨r_inv, hr_inv, hinv_ball⟩ := Metric.eventually_nhds_iff_ball.mp hF_Finv
    by_contra hno; push Not at hno
    have hex : ∀ k : ℕ, ∃ η ∈ G, ‖toOp η - 1‖ < min r_inv (1 / ((k : ℝ) + 1)) ∧ (Finv (toOp η)).2 ≠ 0 := by
      intro k
      obtain ⟨η, hηG, hηdist, hbad⟩ := hno _ (lt_min hr_inv (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)))
      have hFinv_eq : F (Finv (toOp η)) = toOp η := hinv_ball (toOp η) (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_lt_of_le hηdist (min_le_left _ _))
      exact ⟨η, hηG, hηdist, hbad hFinv_eq⟩
    choose η hηG hηdist hYne using hex
    have hη_tend : Tendsto (fun k => toOp (η k)) atTop (𝓝 (1 : MatOp N)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun k hk => ?_⟩
      rw [dist_eq_norm]
      calc ‖toOp (η k) - 1‖ < min r_inv (1 / ((k : ℝ) + 1)) := hηdist k
        _ ≤ 1 / ((k : ℝ) + 1) := min_le_right _ _
        _ ≤ 1 / ((K : ℝ) + 1) := one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hk 1)
        _ < ε := hK
    have hFinv_tend : Tendsto (fun k => Finv (toOp (η k))) atTop (𝓝 (0 : (Fin d → ℝ) × (Fin pDim → ℝ))) := by
      rw [← hFinv_1]; exact hFinv_strict.continuousAt.tendsto.comp hη_tend
    set Xseq : ℕ → Fin d → ℝ := fun k => (Finv (toOp (η k))).1
    set Yseq : ℕ → Fin pDim → ℝ := fun k => (Finv (toOp (η k))).2
    have hY_tend : Tendsto Yseq atTop (𝓝 (0 : Fin pDim → ℝ)) :=
      continuous_snd.continuousAt.tendsto.comp hFinv_tend
    have hexpY_G : ∀ k, NormedSpace.exp (ofOp (Pclm (Yseq k))) ∈ G := fun k => by
      have hF_eq : F (Finv (toOp (η k))) = toOp (η k) := hinv_ball (toOp (η k)) (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_lt_of_le (hηdist k) (min_le_left _ _))
      have hmul : expG L (Xseq k) * NormedSpace.exp (ofOp (Pclm (Yseq k))) = η k := by
        apply toOp_injective
        unfold expG
        rw [toOp_mul, toOp_exp, toOp_exp, toOp_ofOp]
        exact hF_eq
      have hX_inv_G : (expG L (Xseq k))⁻¹ ∈ G := (hG.2.1 _ (expG_mem hL (Xseq k))).2
      have heq : NormedSpace.exp (ofOp (Pclm (Yseq k))) = (expG L (Xseq k))⁻¹ * η k := by
        rw [← hmul, ← Matrix.mul_assoc]
        have hu : IsUnit (expG L (Xseq k)).det := exp_isUnit_det _
        rw [nonsing_inv_mul _ hu, one_mul]
      rw [heq]; exact hG.2.2.1 _ hX_inv_G _ (hηG k)
    set Zseq : ℕ → Fin pDim → ℝ := fun k => ‖Yseq k‖⁻¹ • Yseq k
    have hZ_mem : ∀ k, Zseq k ∈ Metric.sphere (0 : Fin pDim → ℝ) 1 := fun k => by
      have hpos : 0 < ‖Yseq k‖ := norm_pos_iff.mpr (hYne k)
      simp [Zseq, norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
    obtain ⟨Z, hZ_S, φ, hφ_mono, hZ_tend⟩ :=
      (isCompact_sphere (0 : Fin pDim → ℝ) 1).tendsto_subseq hZ_mem
    have hZ_norm : ‖Z‖ = 1 := by simpa [Metric.mem_sphere] using hZ_S
    have hZ_ne : Z ≠ 0 := fun h0 => by simp [h0] at hZ_norm
    have hexpZ_G : ∀ s : ℝ, NormedSpace.exp (s • ofOp (Pclm Z)) ∈ G := by
      intro s
      set m : ℕ → ℤ := fun j => ⌊s / ‖Yseq (φ j)‖⌋
      have hYφ_tend : Tendsto (fun j => ‖Yseq (φ j)‖) atTop (𝓝 0) := by
        simpa using (hY_tend.comp hφ_mono.tendsto_atTop).norm
      have hm_tend : Tendsto (fun j => (m j : ℝ) * ‖Yseq (φ j)‖) atTop (𝓝 s) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hYφ_tend) ε hε
        refine ⟨J, fun j hj => ?_⟩
        have hpos : 0 < ‖Yseq (φ j)‖ := norm_pos_iff.mpr (hYne (φ j))
        have h1 : (m j : ℝ) * ‖Yseq (φ j)‖ ≤ s := (le_div_iff₀ hpos).mp (Int.floor_le _)
        have h2 : s < ((m j : ℝ) + 1) * ‖Yseq (φ j)‖ := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one _)
        have hnorm_lt : ‖Yseq (φ j)‖ < ε := by
          have := hJ j hj; simpa [Real.dist_eq, abs_of_pos hpos] using this
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      have harg_tend : Tendsto (fun j => (m j : ℝ) • Pclm (Yseq (φ j))) atTop (𝓝 (s • Pclm Z)) := by
        have hZ1_tend : Tendsto (fun j => Pclm (Zseq (φ j))) atTop (𝓝 (Pclm Z)) :=
          Pclm.continuous.continuousAt.tendsto.comp hZ_tend
        have heq : (fun j => (m j : ℝ) • Pclm (Yseq (φ j))) =
            fun j => ((m j : ℝ) * ‖Yseq (φ j)‖) • Pclm (Zseq (φ j)) := by
          ext j
          have hpos : 0 < ‖Yseq (φ j)‖ := norm_pos_iff.mpr (hYne (φ j))
          simp only [Zseq, map_smul, smul_smul, mul_assoc,
            mul_inv_cancel₀ (ne_of_gt hpos), mul_one]
        rw [heq]; exact hm_tend.smul hZ1_tend
      let : NormedAlgebra ℚ (MatOp N) := NormedAlgebra.restrictScalars ℚ ℝ (MatOp N)
      have hexp_op_tend : Tendsto (fun j => NormedSpace.exp ((m j : ℝ) • Pclm (Yseq (φ j)))) atTop
          (𝓝 (NormedSpace.exp (s • Pclm Z))) :=
        NormedSpace.exp_continuous.continuousAt.tendsto.comp harg_tend
      have hexp_mat_tend : Tendsto (fun j => NormedSpace.exp ((m j : ℝ) • ofOp (Pclm (Yseq (φ j))))) atTop
          (𝓝 (NormedSpace.exp (s • ofOp (Pclm Z)))) := by
        have h1 : Tendsto (fun j => ofOp (NormedSpace.exp ((m j : ℝ) • Pclm (Yseq (φ j))))) atTop
            (𝓝 (ofOp (NormedSpace.exp (s • Pclm Z)))) :=
          continuous_ofOp.continuousAt.tendsto.comp hexp_op_tend
        have hcongr : (fun j => ofOp (NormedSpace.exp ((m j : ℝ) • Pclm (Yseq (φ j))))) =
            fun j => NormedSpace.exp ((m j : ℝ) • ofOp (Pclm (Yseq (φ j)))) := by
          funext j; apply toOp_injective; rw [toOp_ofOp, toOp_exp, toOp_smul, toOp_ofOp]
        have hlim : ofOp (NormedSpace.exp (s • Pclm Z)) = NormedSpace.exp (s • ofOp (Pclm Z)) := by
          apply toOp_injective; rw [toOp_ofOp, toOp_exp, toOp_smul, toOp_ofOp]
        rwa [hcongr, hlim] at h1
      exact hG.2.2.2 _ _ (fun j => exp_int_smul_mem hG (hexpY_G (φ j)) (m j))
        hexp_mat_tend (exp_isUnit_det _)
    obtain ⟨ξ, hξ⟩ := (hL.2 (ofOp (Pclm Z))).mpr hexpZ_G
    have hZ_in_g : Pclm Z ∈ gSub := ⟨ξ, by
      show toOp (L ξ) = Pclm Z; rw [hξ, toOp_ofOp]⟩
    have hZ0 : POp Z = 0 := (Submodule.mem_bot ℝ).mp (hcompl.disjoint.le_bot ⟨hZ_in_g, hPOp_mem Z⟩)
    exact hZ_ne (hPOp_inj (by simpa using hZ0))
  -- Part 1: Chart & norm comparability
  have hpart1 : ∃ rG Clog Cexp : ℝ, 0 < rG ∧ 0 < Clog ∧ 0 < Cexp ∧
      (∀ η ∈ G, frob (η - 1) < rG → ∃ ξ : Fin d → ℝ, expG L ξ = η ∧ ‖ξ‖ ≤ Clog * frob (η - 1)) ∧
      (∀ ξ : Fin d → ℝ, ‖ξ‖ < 1 → frob (expG L ξ - 1) ≤ Cexp * ‖ξ‖) := by
    obtain ⟨r0, hr0, hC0⟩ := hCartan
    have hlin_log : DifferentiableAt ℝ (fun Δ : MatOp N => (Finv (1 + Δ)).1) (0 : MatOp N) := by
      have hadd : HasFDerivAt (fun Δ : MatOp N => (1 : MatOp N) + Δ)
          (ContinuousLinearMap.id ℝ (MatOp N)) (0 : MatOp N) :=
        (hasFDerivAt_id (0 : MatOp N)).const_add (1 : MatOp N)
      have hFinv_at : HasFDerivAt Finv
          (eCLE.symm : MatOp N →L[ℝ] (Fin d → ℝ) × (Fin pDim → ℝ)) ((1 : MatOp N) + 0) := by
        rw [add_zero]; exact hFinv_strict.hasFDerivAt
      exact (hasFDerivAt_fst.comp (0 : MatOp N) (hFinv_at.comp (0 : MatOp N) hadd)).differentiableAt
    obtain ⟨r1, C1, hr1, hC1, hlog_b⟩ := differentiableAt_linear_bound hlin_log (by simp [hFinv_1])
    have hexp_lip : ∃ Cexp > 0, ∀ ξ : Fin d → ℝ, ‖ξ‖ < 1 → frob (expG L ξ - 1) ≤ Cexp * ‖ξ‖ := by
      have hcd : ContDiff ℝ 1 (fun ξ : Fin d → ℝ => NormedSpace.exp (Lclm ξ) - 1) :=
        ((contDiff_iff_contDiffAt.mpr fun X => (NormedSpace.exp_analytic X).contDiffAt).comp Lclm.contDiff).sub
          contDiff_const
      have hfd_cont : Continuous (fun ξ : Fin d → ℝ => ‖fderiv ℝ (fun x => NormedSpace.exp (Lclm x) - 1) ξ‖) :=
        (hcd.continuous_fderiv (by norm_num)).norm
      obtain ⟨xmax, _, hxmax⟩ := (isCompact_closedBall (0 : Fin d → ℝ) 1).exists_isMaxOn
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hfd_cont.continuousOn
      set M_d := max ‖fderiv ℝ (fun x => NormedSpace.exp (Lclm x) - 1) xmax‖ 1
      refine ⟨c2 * M_d, by positivity, fun ξ hξ => ?_⟩
      have hmv : ‖(NormedSpace.exp (Lclm ξ) - 1) - (NormedSpace.exp (Lclm 0) - 1)‖ ≤ M_d * ‖ξ - 0‖ :=
        (convex_closedBall (0 : Fin d → ℝ) 1).norm_image_sub_le_of_norm_fderiv_le
          (fun y _ => hcd.differentiable (by norm_num) y)
          (fun y hy => le_trans (hxmax hy) (le_max_left _ _))
          (Metric.mem_closedBall_self zero_le_one)
          (by simpa [Metric.mem_closedBall] using le_of_lt hξ)
      simp only [map_zero, NormedSpace.exp_zero, sub_self, sub_zero] at hmv
      have hto : toOp (expG L ξ - 1) = NormedSpace.exp (Lclm ξ) - 1 := by
        unfold expG; rw [toOp_sub, toOp_exp, toOp_one]; rfl
      calc frob (expG L ξ - 1) ≤ c2 * ‖toOp (expG L ξ - 1)‖ := (hfeq _).2
        _ ≤ c2 * (M_d * ‖ξ‖) := by rw [hto]; exact mul_le_mul_of_nonneg_left hmv (le_of_lt hc2)
        _ = (c2 * M_d) * ‖ξ‖ := by ring
    obtain ⟨Cexp, hCexp, hexp_b⟩ := hexp_lip
    refine ⟨c1 * min r0 r1, C1 / c1, Cexp, by positivity, by positivity, hCexp, ?_, hexp_b⟩
    intro η hηG hfrob
    have hnorm_lt : ‖toOp η - 1‖ < min r0 r1 := by
      have h1 := (hfeq (η - 1)).1
      rw [toOp_sub, toOp_one] at h1
      exact (mul_lt_mul_iff_right₀ hc1).mp (lt_of_le_of_lt h1 hfrob)
    obtain ⟨hF_eq, hY0⟩ := hC0 η hηG (lt_of_lt_of_le hnorm_lt (min_le_left _ _))
    refine ⟨(Finv (toOp η)).1, ?_, ?_⟩
    · apply toOp_injective
      have : F ((Finv (toOp η)).1, 0) = toOp η := by
        have heq : ((Finv (toOp η)).1, (0 : Fin pDim → ℝ)) = Finv (toOp η) := Prod.ext rfl hY0.symm
        rw [heq]; exact hF_eq
      unfold expG; rw [toOp_exp]
      change NormedSpace.exp (Lclm (Finv (toOp η)).1) = toOp η
      simpa [F, NormedSpace.exp_zero] using this
    · have hb := hlog_b (toOp η - 1) (lt_of_lt_of_le hnorm_lt (min_le_right _ _))
      have h1add : (1 : MatOp N) + (toOp η - 1) = toOp η := add_sub_cancel 1 (toOp η)
      rw [h1add] at hb
      have h1 := (hfeq (η - 1)).1; rw [toOp_sub, toOp_one] at h1
      calc ‖(Finv (toOp η)).1‖ ≤ C1 * ‖toOp η - 1‖ := hb
        _ ≤ C1 * (frob (η - 1) / c1) :=
            mul_le_mul_of_nonneg_left ((le_div_iff₀ hc1).mpr (by linarith)) (le_of_lt hC1)
        _ = (C1 / c1) * frob (η - 1) := by ring
  -- Part 2: BCH quadratic remainder
  have hpart2 : ∃ rbch Cbch : ℝ, 0 < rbch ∧ 0 < Cbch ∧
      ∀ a b : Fin d → ℝ, ‖a‖ < rbch → ‖b‖ < rbch →
        ∃ c : Fin d → ℝ, expG L c = expG L a * expG L b ∧
          ‖c - (a + b)‖ ≤ Cbch * (‖a‖ + ‖b‖) ^ 2 := by
    obtain ⟨r0, hr0, hC0⟩ := hCartan
    set prodMap : (Fin d → ℝ) × (Fin d → ℝ) → MatOp N :=
      fun p => NormedSpace.exp (Lclm p.1) * NormedSpace.exp (Lclm p.2)
    set bchErr : (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) :=
      fun p => (Finv (prodMap p)).1 - (p.1 + p.2)
    have hprod0 : prodMap (0 : (Fin d → ℝ) × (Fin d → ℝ)) = 1 := by simp [prodMap, NormedSpace.exp_zero]
    have hprod_c2 : ContDiffAt ℝ 2 prodMap (0 : (Fin d → ℝ) × (Fin d → ℝ)) := by
      have h1 : ContDiffAt ℝ 2 (fun p : (Fin d → ℝ) × (Fin d → ℝ) => NormedSpace.exp (Lclm p.1))
          (0 : (Fin d → ℝ) × (Fin d → ℝ)) :=
        (NormedSpace.exp_analytic _).contDiffAt.comp (0 : (Fin d → ℝ) × (Fin d → ℝ))
          (Lclm.contDiff.contDiffAt.comp (0 : (Fin d → ℝ) × (Fin d → ℝ)) contDiffAt_fst)
      have h2 : ContDiffAt ℝ 2 (fun p : (Fin d → ℝ) × (Fin d → ℝ) => NormedSpace.exp (Lclm p.2))
          (0 : (Fin d → ℝ) × (Fin d → ℝ)) :=
        (NormedSpace.exp_analytic _).contDiffAt.comp (0 : (Fin d → ℝ) × (Fin d → ℝ))
          (Lclm.contDiff.contDiffAt.comp (0 : (Fin d → ℝ) × (Fin d → ℝ)) contDiffAt_snd)
      exact h1.mul h2
    have hprod_fd : HasFDerivAt prodMap
        (Lclm.comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) +
         Lclm.comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))) (0 : (Fin d → ℝ) × (Fin d → ℝ)) :=
      (hasStrictFDerivAt_exp_prod_clm Lclm Lclm).hasFDerivAt
    have hbch_c2 : ContDiffAt ℝ 2 bchErr (0 : (Fin d → ℝ) × (Fin d → ℝ)) := by
      have hFinv_at : ContDiffAt ℝ 2 Finv (prodMap (0 : (Fin d → ℝ) × (Fin d → ℝ))) := by
        rw [hprod0]; exact hFinv_c2
      have h1 : ContDiffAt ℝ 2 (fun p => (Finv (prodMap p)).1) (0 : (Fin d → ℝ) × (Fin d → ℝ)) :=
        contDiffAt_fst.comp (0 : (Fin d → ℝ) × (Fin d → ℝ))
          (hFinv_at.comp (0 : (Fin d → ℝ) × (Fin d → ℝ)) hprod_c2)
      have h2 : ContDiffAt ℝ 2 (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2) (0 : (Fin d → ℝ) × (Fin d → ℝ)) :=
        contDiffAt_fst.add contDiffAt_snd
      exact h1.sub h2
    have hbch_fd : HasFDerivAt bchErr (0 : ((Fin d → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin d → ℝ))
        (0 : (Fin d → ℝ) × (Fin d → ℝ)) := by
      have hFinv_fd : HasFDerivAt Finv
          (eCLE.symm : MatOp N →L[ℝ] (Fin d → ℝ) × (Fin pDim → ℝ))
          (prodMap (0 : (Fin d → ℝ) × (Fin d → ℝ))) := by
        rw [hprod0]; exact hFinv_strict.hasFDerivAt
      have hcomp := hasFDerivAt_fst.comp (0 : (Fin d → ℝ) × (Fin d → ℝ))
        (hFinv_fd.comp (0 : (Fin d → ℝ) × (Fin d → ℝ)) hprod_fd)
      have hsum : HasFDerivAt (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2)
          ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) +
           (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))) (0 : (Fin d → ℝ) × (Fin d → ℝ)) :=
        hasFDerivAt_fst.add hasFDerivAt_snd
      have hzero : ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin pDim → ℝ)).comp
          ((eCLE.symm : MatOp N →L[ℝ] (Fin d → ℝ) × (Fin pDim → ℝ)).comp
            (Lclm.comp (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) +
             Lclm.comp (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))))) -
          ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin d → ℝ)) +
           (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin d → ℝ))) = 0 := by
        apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
        have hsymm : ∀ w : Fin d → ℝ, eCLE.symm (Lclm w) = (w, 0) := fun w => by
          have hw : eCLE (w, 0) = Lclm w := by change LOp w + POp 0 = LOp w; simp
          rw [← hw, ContinuousLinearEquiv.symm_apply_apply]
        simp [hsymm]
      rw [← hzero]; exact hcomp.sub hsum
    obtain ⟨r_q, C_q, hr_q, hC_q, hquad⟩ := contDiffAt_two_quadratic_bound hbch_c2
      (by simp [bchErr, hprod0, hFinv_1]) hbch_fd
    have hev_r0 : ∀ᶠ p in 𝓝 (0 : (Fin d → ℝ) × (Fin d → ℝ)), ‖prodMap p - 1‖ < r0 :=
      ((hprod_c2.continuousAt.sub continuousAt_const).norm).eventually
        (Iio_mem_nhds (by simpa [hprod0] using hr0))
    obtain ⟨r_p, hr_p, hball_p⟩ := Metric.eventually_nhds_iff_ball.mp hev_r0
    refine ⟨min r_q r_p, C_q, lt_min hr_q hr_p, hC_q, fun a b ha hb => ?_⟩
    have hp_norm : ‖(a, b)‖ < min r_q r_p := by rw [Prod.norm_def]; exact max_lt ha hb
    have hprod_eq : toOp (expG L a * expG L b) = prodMap (a, b) := by
      unfold expG; rw [toOp_mul, toOp_exp, toOp_exp]; rfl
    have hprod_G : expG L a * expG L b ∈ G := hG.2.2.1 _ (expG_mem hL a) _ (expG_mem hL b)
    have hprod_r0 : ‖toOp (expG L a * expG L b) - 1‖ < r0 := by
      rw [hprod_eq]; exact hball_p (a, b) (by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hp_norm (min_le_right _ _))
    obtain ⟨hF_eq, hY0⟩ := hC0 (expG L a * expG L b) hprod_G hprod_r0
    rw [hprod_eq] at hF_eq hY0
    refine ⟨(Finv (prodMap (a, b))).1, ?_, ?_⟩
    · apply toOp_injective
      rw [hprod_eq]; unfold expG; rw [toOp_exp]
      have : F ((Finv (prodMap (a, b))).1, 0) = prodMap (a, b) := by
        have heq : ((Finv (prodMap (a, b))).1, (0 : Fin pDim → ℝ)) = Finv (prodMap (a, b)) :=
          Prod.ext rfl hY0.symm
        rw [heq]; exact hF_eq
      change NormedSpace.exp (Lclm (Finv (prodMap (a, b))).1) = prodMap (a, b)
      simpa [F, NormedSpace.exp_zero] using this
    · have hq := hquad (a, b) (lt_of_lt_of_le hp_norm (min_le_left _ _))
      have hmax_le : ‖(a, b)‖ ≤ ‖a‖ + ‖b‖ := by
        rw [Prod.norm_def]; exact max_le (le_add_of_nonneg_right (norm_nonneg b))
          (le_add_of_nonneg_left (norm_nonneg a))
      calc ‖(Finv (prodMap (a, b))).1 - (a + b)‖ ≤ C_q * ‖(a, b)‖ ^ 2 := hq
        _ ≤ C_q * (‖a‖ + ‖b‖) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmax_le 2) (le_of_lt hC_q)
  exact ⟨hpart1, hpart2⟩

/-! ### Innovation Linearization Quadratic Remainder (working in `MatOp N`, ZERO diamonds!) -/

lemma innovation_quadratic_bound {N d K : ℕ} (left : Bool)
    (G : Set (Matrix (Fin N) (Fin N) ℝ)) (hG : IsMatrixLieGroup G)
    (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ)
    (dvec : Fin K → Fin N → ℝ) :
    ∃ rinn Cinn : ℝ, 0 < rinn ∧ 0 < Cinn ∧
      ∀ (χ : Matrix (Fin N) (Fin N) ℝ), χ ∈ G →
        ∀ ξ : Fin d → ℝ, ‖ξ‖ < rinn →
          ‖innovation left dvec (perturbed left L χ ξ) (fun i => obsY left χ (dvec i)) +
            obsH left L dvec *ᵥ ξ‖ ≤ Cinn * ‖ξ‖ ^ 2 := by
  set innOfXi : (Fin d → ℝ) → (Fin K × Fin N → ℝ) := fun ξ p =>
    ((if left then expG L (-ξ) else expG L ξ) *ᵥ dvec p.1) p.2 - dvec p.1 p.2
  have hinn_indep : ∀ (χ : Matrix (Fin N) (Fin N) ℝ), χ ∈ G → ∀ ξ : Fin d → ℝ,
      innovation left dvec (perturbed left L χ ξ) (fun i => obsY left χ (dvec i)) = innOfXi ξ := by
    intro χ hχ ξ
    have huχ := (hG.2.1 χ hχ).1
    have huE : IsUnit (expG L ξ).det := exp_isUnit_det (L ξ)
    ext ⟨i, a⟩
    unfold innovation perturbed obsY innOfXi
    cases left <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ huχ, mul_one]
    · have hinv_prod : (χ * expG L ξ)⁻¹ = expG L (-ξ) * χ⁻¹ := by
        apply Matrix.inv_eq_left_inv
        calc expG L (-ξ) * χ⁻¹ * (χ * expG L ξ)
            = expG L (-ξ) * (χ⁻¹ * χ) * expG L ξ := by simp only [Matrix.mul_assoc]
          _ = expG L (-ξ) * expG L ξ := by rw [nonsing_inv_mul _ huχ, mul_one]
          _ = 1 := by rw [← expG_inv, nonsing_inv_mul _ huE]
      rw [hinv_prod, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ huχ, mul_one]
  have hobsH_eq : ∀ ξ : Fin d → ℝ, ∀ p : Fin K × Fin N,
      (obsH left L dvec *ᵥ ξ) p = (if left then (1 : ℝ) else -1) * (L ξ *ᵥ dvec p.1) p.2 := by
    intro ξ ⟨i, a⟩
    have hL_sum : L ξ = ∑ j : Fin d, ξ j • L (Pi.single j 1) := by
      have hxi : ξ = ∑ j : Fin d, ξ j • (Pi.single j 1 : Fin d → ℝ) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hxi, map_sum]
      congr 1; ext j; rw [map_smul]
    change ∑ j : Fin d, ((if left then (1 : ℝ) else -1) * ∑ k : Fin N, L (Pi.single j 1) a k * dvec i k) * ξ j =
      (if left then (1 : ℝ) else -1) * ∑ k : Fin N, L ξ a k * dvec i k
    rw [hL_sum]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1; ext j; congr 1; ext k; ring
  set g : (Fin d → ℝ) → (Fin K × Fin N → ℝ) := fun ξ => innOfXi ξ + obsH left L dvec *ᵥ ξ
  set sgn : ℝ := if left then -1 else 1
  set LOp : (Fin d → ℝ) →L[ℝ] MatOp N := ((toOpLinearEquiv N).toLinearMap.comp (sgn • L)).toContinuousLinearMap
  have hinn_eq : ∀ ξ p, innOfXi ξ p = (NormedSpace.exp (LOp ξ) (dvec p.1)) p.2 - dvec p.1 p.2 := by
    intro ξ p
    have hexp_op : NormedSpace.exp (LOp ξ) = toOp (if left then expG L (-ξ) else expG L ξ) := by
      cases left <;> simp [LOp, sgn, expG, toOp_exp, toOpLinearEquiv, map_neg]
    rw [hexp_op]; rfl
  have hg_c2 : ContDiffAt ℝ 2 g (0 : Fin d → ℝ) := by
    rw [contDiffAt_pi]
    intro p
    set evalP : MatOp N →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (dvec p.1))
    have h1 : ContDiffAt ℝ 2 (fun ξ : Fin d → ℝ => evalP (NormedSpace.exp (LOp ξ)) - dvec p.1 p.2) (0 : Fin d → ℝ) :=
      (evalP.contDiff.contDiffAt.comp (0 : Fin d → ℝ)
        ((NormedSpace.exp_analytic _).contDiffAt.comp (0 : Fin d → ℝ) LOp.contDiff.contDiffAt)).sub
        contDiffAt_const
    have h2 : ContDiffAt ℝ 2 (fun ξ : Fin d → ℝ => (obsH left L dvec *ᵥ ξ) p) (0 : Fin d → ℝ) :=
      ((LinearMap.proj p).comp (obsH left L dvec).mulVecLin).toContinuousLinearMap.contDiff.contDiffAt
    have hfun : (fun ξ => g ξ p) = fun ξ => (evalP (NormedSpace.exp (LOp ξ)) - dvec p.1 p.2) +
        (obsH left L dvec *ᵥ ξ) p := by
      ext ξ; simp [g, hinn_eq, evalP]
    rw [hfun]; exact h1.add h2
  have hg_fd : HasFDerivAt g (0 : (Fin d → ℝ) →L[ℝ] (Fin K × Fin N → ℝ)) (0 : Fin d → ℝ) := by
    have h0pi : (0 : (Fin d → ℝ) →L[ℝ] (Fin K × Fin N → ℝ)) = ContinuousLinearMap.pi (fun _ => 0) := by
      ext v p; rfl
    rw [h0pi, hasFDerivAt_pi]
    intro p
    set evalP : MatOp N →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (dvec p.1))
    have h1 : HasFDerivAt (fun ξ : Fin d → ℝ => evalP (NormedSpace.exp (LOp ξ)) - dvec p.1 p.2)
        (evalP.comp LOp) (0 : Fin d → ℝ) := by
      have h0 : HasStrictFDerivAt (NormedSpace.exp : MatOp N → MatOp N)
          (1 : MatOp N →L[ℝ] MatOp N) (LOp (0 : Fin d → ℝ)) := by
        rw [map_zero]; exact hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := MatOp N)
      have hexp0 : HasStrictFDerivAt (fun ξ : Fin d → ℝ => NormedSpace.exp (LOp ξ)) LOp (0 : Fin d → ℝ) := by
        have hcomp := h0.comp (0 : Fin d → ℝ) LOp.hasStrictFDerivAt
        change HasStrictFDerivAt (fun ξ : Fin d → ℝ => NormedSpace.exp (LOp ξ))
          ((ContinuousLinearMap.id ℝ (MatOp N)).comp LOp) (0 : Fin d → ℝ) at hcomp
        rwa [ContinuousLinearMap.id_comp] at hcomp
      exact ((evalP.hasStrictFDerivAt.comp (0 : Fin d → ℝ) hexp0).sub_const (dvec p.1 p.2)).hasFDerivAt
    set obsP : (Fin d → ℝ) →L[ℝ] ℝ :=
      ((LinearMap.proj p).comp (obsH left L dvec).mulVecLin).toContinuousLinearMap
    have h2 : HasFDerivAt (fun ξ : Fin d → ℝ => (obsH left L dvec *ᵥ ξ) p) obsP (0 : Fin d → ℝ) := obsP.hasFDerivAt
    have hfun : (fun ξ => g ξ p) = fun ξ => (evalP (NormedSpace.exp (LOp ξ)) - dvec p.1 p.2) +
        (obsH left L dvec *ᵥ ξ) p := by
      ext ξ; simp [g, hinn_eq, evalP]
    rw [hfun]
    have hsum : evalP.comp LOp + obsP = 0 := by
      ext v
      have hobs_v := hobsH_eq v p
      have hobsP_v : obsP v = (obsH left L dvec *ᵥ v) p := rfl
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        _root_.zero_apply, hobsP_v, hobs_v]
      cases left <;> simp [evalP, LOp, sgn, toOpLinearEquiv, toOp_apply, Matrix.neg_mulVec]
    rw [← hsum]; exact h1.add h2
  have hg0 : g 0 = 0 := by
    ext p; simp [g, hinn_eq, NormedSpace.exp_zero]
  obtain ⟨rinn, Cinn, hrinn, hCinn, hquad⟩ := contDiffAt_two_quadratic_bound hg_c2 hg0 hg_fd
  refine ⟨rinn, Cinn, hrinn, hCinn, fun χ hχ ξ hξ => ?_⟩
  rw [hinn_indep χ hχ ξ]; exact hquad ξ hξ

end LieChartProof

open InvariantEKF LieChartProof

theorem solution {N d K : ℕ} (left : Bool)
    (G : Set (Matrix (Fin N) (Fin N) ℝ)) (hG : IsMatrixLieGroup G)
    (L : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ) (hL : IsLieAlgebraCoords G L)
    (dvec : Fin K → Fin N → ℝ) :
    (∃ rG Clog Cexp : ℝ, 0 < rG ∧ 0 < Clog ∧ 0 < Cexp ∧
      (∀ η ∈ G, frob (η - 1) < rG → ∃ ξ : Fin d → ℝ, expG L ξ = η ∧ ‖ξ‖ ≤ Clog * frob (η - 1)) ∧
      (∀ ξ : Fin d → ℝ, ‖ξ‖ < 1 → frob (expG L ξ - 1) ≤ Cexp * ‖ξ‖)) ∧
    (∀ ML : ℝ, 0 < ML → ∃ rupd Cr : ℝ, 0 < rupd ∧ 0 < Cr ∧
      ∀ (χ : Matrix (Fin N) (Fin N) ℝ), χ ∈ G →
        ∀ (ξ : Fin d → ℝ), ‖ξ‖ < rupd →
          ∀ (Ln : Matrix (Fin d) (Fin K × Fin N) ℝ), frob Ln ≤ ML →
            ∃ ξ' : Fin d → ℝ,
              invError left χ
                (iekfUpdate left L (perturbed left L χ ξ)
                  (Ln *ᵥ innovation left dvec (perturbed left L χ ξ)
                    (fun i => obsY left χ (dvec i)))) = expG L ξ' ∧
              ‖ξ' - (1 - Ln * obsH left L dvec) *ᵥ ξ‖ ≤ Cr * ‖ξ‖ ^ 2) := by
  obtain ⟨hchart, ⟨rbch, Cbch, hrbch, hCbch, hbch⟩⟩ := lie_chart_and_bch G hG L hL
  obtain ⟨rinn, Cinn, hrinn, hCinn, hinn⟩ := innovation_quadratic_bound left G hG L dvec
  refine ⟨hchart, fun ML hML => ?_⟩
  have hmul_norm : ∀ (A : Matrix (Fin d) (Fin K × Fin N) ℝ) (v : Fin K × Fin N → ℝ),
      ‖A *ᵥ v‖ ≤ frob A * Real.sqrt ((K * N : ℕ) : ℝ) * ‖v‖ := by
    intro A v
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (frob_nonneg A) (Real.sqrt_nonneg _)) (norm_nonneg v))]
    intro i; rw [Real.norm_eq_abs]
    have hcs : ((A *ᵥ v) i) ^ 2 ≤ (frob A) ^ 2 * (∑ p : Fin K × Fin N, (v p) ^ 2) := by
      have h1 : ((A *ᵥ v) i) ^ 2 ≤ (∑ p : Fin K × Fin N, (A i p) ^ 2) * (∑ p : Fin K × Fin N, (v p) ^ 2) := by
        simpa [mulVec, dotProduct] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K × Fin N)) (fun p => A i p) v
      have hrow : ∑ p : Fin K × Fin N, (A i p) ^ 2 ≤ (frob A) ^ 2 := by
        rw [frob_sq]
        exact Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun p _ => sq_nonneg (A i' p))
          (Finset.mem_univ i)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hrow (Finset.sum_nonneg fun p _ => sq_nonneg (v p)))
    have hv_sum : ∑ p : Fin K × Fin N, (v p) ^ 2 ≤ ((K * N : ℕ) : ℝ) * ‖v‖ ^ 2 := by
      calc ∑ p : Fin K × Fin N, (v p) ^ 2
          ≤ ∑ _p : Fin K × Fin N, ‖v‖ ^ 2 := Finset.sum_le_sum fun p _ => by
            have hp : |v p| ≤ ‖v‖ := norm_le_pi_norm v p
            nlinarith [sq_abs (v p), abs_nonneg (v p)]
        _ = ((K * N : ℕ) : ℝ) * ‖v‖ ^ 2 := by simp [Fintype.card_prod]
    have hsq : ((A *ᵥ v) i) ^ 2 ≤ (frob A * Real.sqrt ((K * N : ℕ) : ℝ) * ‖v‖) ^ 2 := by
      calc ((A *ᵥ v) i) ^ 2
          ≤ (frob A) ^ 2 * (((K * N : ℕ) : ℝ) * ‖v‖ ^ 2) :=
            le_trans hcs (mul_le_mul_of_nonneg_left hv_sum (sq_nonneg _))
        _ = (frob A * Real.sqrt ((K * N : ℕ) : ℝ) * ‖v‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (((A *ᵥ v) i) ^ 2)
        ≤ Real.sqrt ((frob A * Real.sqrt ((K * N : ℕ) : ℝ) * ‖v‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = frob A * Real.sqrt ((K * N : ℕ) : ℝ) * ‖v‖ :=
          Real.sqrt_sq (mul_nonneg (mul_nonneg (frob_nonneg A) (Real.sqrt_nonneg _)) (norm_nonneg v))
  set Ckn : ℝ := Real.sqrt ((K * N : ℕ) : ℝ) + 1
  have hCkn : 0 < Ckn := by positivity
  set H := obsH left L dvec
  set CH : ℝ := frob H * Real.sqrt (d : ℝ) + 1
  have hCH : 0 < CH := add_pos_of_nonneg_of_pos (mul_nonneg (frob_nonneg H) (Real.sqrt_nonneg _)) one_pos
  have hH_norm : ∀ ξ : Fin d → ℝ, ‖H *ᵥ ξ‖ ≤ CH * ‖ξ‖ := by
    intro ξ
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_of_lt hCH) (norm_nonneg ξ))]
    intro p; rw [Real.norm_eq_abs]
    have hcs : ((H *ᵥ ξ) p) ^ 2 ≤ (frob H) ^ 2 * ((d : ℝ) * ‖ξ‖ ^ 2) := by
      have h1 : ((H *ᵥ ξ) p) ^ 2 ≤ (∑ j : Fin d, (H p j) ^ 2) * (∑ j : Fin d, (ξ j) ^ 2) := by
        simpa [mulVec, dotProduct] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun j => H p j) ξ
      have hrow : ∑ j : Fin d, (H p j) ^ 2 ≤ (frob H) ^ 2 := by
        rw [frob_sq]
        exact Finset.single_le_sum (fun p' _ => Finset.sum_nonneg fun j _ => sq_nonneg (H p' j))
          (Finset.mem_univ p)
      have hxi_sum : ∑ j : Fin d, (ξ j) ^ 2 ≤ (d : ℝ) * ‖ξ‖ ^ 2 := by
        calc ∑ j : Fin d, (ξ j) ^ 2
            ≤ ∑ _j : Fin d, ‖ξ‖ ^ 2 := Finset.sum_le_sum fun j _ => by
              have hj : |ξ j| ≤ ‖ξ‖ := norm_le_pi_norm ξ j
              nlinarith [sq_abs (ξ j), abs_nonneg (ξ j)]
          _ = (d : ℝ) * ‖ξ‖ ^ 2 := by simp
      exact le_trans h1 (mul_le_mul hrow hxi_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    have hsq : ((H *ᵥ ξ) p) ^ 2 ≤ (CH * ‖ξ‖) ^ 2 := by
      have hle : frob H * Real.sqrt (d : ℝ) ≤ CH := by dsimp [CH]; linarith
      calc ((H *ᵥ ξ) p) ^ 2 ≤ (frob H * Real.sqrt (d : ℝ) * ‖ξ‖) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
        _ ≤ (CH * ‖ξ‖) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg (mul_nonneg (frob_nonneg H) (Real.sqrt_nonneg _)) (norm_nonneg ξ))
              (mul_le_mul_of_nonneg_right hle (norm_nonneg ξ)) 2
    rw [← Real.sqrt_sq_eq_abs]
    calc Real.sqrt (((H *ᵥ ξ) p) ^ 2) ≤ Real.sqrt ((CH * ‖ξ‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = CH * ‖ξ‖ := Real.sqrt_sq (mul_nonneg (le_of_lt hCH) (norm_nonneg ξ))
  set Kζ : ℝ := ML * Ckn * (CH + Cinn)
  have hKζ : 0 < Kζ := by positivity
  set rupd : ℝ := min (min rbch rinn) (min 1 (rbch / Kζ))
  have hrupd : 0 < rupd := lt_min (lt_min hrbch hrinn) (lt_min one_pos (div_pos hrbch hKζ))
  set Cr : ℝ := Cbch * (1 + Kζ) ^ 2 + ML * Ckn * Cinn
  refine ⟨rupd, Cr, hrupd, by positivity, fun χ hχ ξ hξ Ln hLn => ?_⟩
  have hξ_rbch : ‖ξ‖ < rbch := lt_of_lt_of_le hξ (le_trans (min_le_left _ _) (min_le_left _ _))
  have hξ_rinn : ‖ξ‖ < rinn := lt_of_lt_of_le hξ (le_trans (min_le_left _ _) (min_le_right _ _))
  have hξ_1 : ‖ξ‖ < 1 := lt_of_lt_of_le hξ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hξ_K : ‖ξ‖ < rbch / Kζ := lt_of_lt_of_le hξ (le_trans (min_le_right _ _) (min_le_right _ _))
  set inn := innovation left dvec (perturbed left L χ ξ) (fun i => obsY left χ (dvec i))
  set ρ := inn + H *ᵥ ξ
  have hρ_le : ‖ρ‖ ≤ Cinn * ‖ξ‖ ^ 2 := hinn χ hχ ξ hξ_rinn
  set ζ := Ln *ᵥ inn
  have hinn_norm : ‖inn‖ ≤ (CH + Cinn) * ‖ξ‖ := by
    have h1 : inn = ρ - H *ᵥ ξ := by simp [ρ]
    rw [h1]
    calc ‖ρ - H *ᵥ ξ‖ ≤ ‖ρ‖ + ‖H *ᵥ ξ‖ := norm_sub_le _ _
      _ ≤ Cinn * ‖ξ‖ ^ 2 + CH * ‖ξ‖ := add_le_add hρ_le (hH_norm ξ)
      _ ≤ Cinn * ‖ξ‖ + CH * ‖ξ‖ := by
          have : ‖ξ‖ ^ 2 ≤ ‖ξ‖ := by nlinarith [norm_nonneg ξ]
          nlinarith
      _ = (CH + Cinn) * ‖ξ‖ := by ring
  have hζ_norm : ‖ζ‖ ≤ Kζ * ‖ξ‖ := by
    have h1 := hmul_norm Ln inn
    have h2 : frob Ln * Real.sqrt ((K * N : ℕ) : ℝ) ≤ ML * Ckn := by
      have : Real.sqrt ((K * N : ℕ) : ℝ) ≤ Ckn := by dsimp [Ckn]; linarith
      exact mul_le_mul hLn this (Real.sqrt_nonneg _) (le_of_lt hML)
    calc ‖ζ‖ ≤ (frob Ln * Real.sqrt ((K * N : ℕ) : ℝ)) * ‖inn‖ := h1
      _ ≤ (ML * Ckn) * ((CH + Cinn) * ‖ξ‖) := mul_le_mul h2 hinn_norm (norm_nonneg _) (by positivity)
      _ = Kζ * ‖ξ‖ := by dsimp [Kζ]; ring
  have hζ_rbch : ‖ζ‖ < rbch := by
    calc ‖ζ‖ ≤ Kζ * ‖ξ‖ := hζ_norm
      _ < Kζ * (rbch / Kζ) := mul_lt_mul_of_pos_left hξ_K hKζ
      _ = rbch := mul_div_cancel₀ _ (ne_of_gt hKζ)
  have huχ := (hG.2.1 χ hχ).1
  have hstep : ∃ ξ' : Fin d → ℝ,
      invError left χ (iekfUpdate left L (perturbed left L χ ξ) ζ) = expG L ξ' ∧
      ‖ξ' - (ξ + ζ)‖ ≤ Cbch * (‖ξ‖ + ‖ζ‖) ^ 2 := by
    cases left
    · obtain ⟨ξ', hξ'_eq, hξ'_b⟩ := hbch ζ ξ hζ_rbch hξ_rbch
      refine ⟨ξ', ?_, ?_⟩
      · simp only [invError, iekfUpdate, perturbed, Bool.false_eq_true, ↓reduceIte]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ huχ, mul_one, hξ'_eq]
      · simpa [add_comm] using hξ'_b
    · obtain ⟨ξ', hξ'_eq, hξ'_b⟩ := hbch ξ ζ hξ_rbch hζ_rbch
      refine ⟨ξ', ?_, hξ'_b⟩
      simp only [invError, iekfUpdate, perturbed, ↓reduceIte]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ huχ, one_mul, hξ'_eq]
  obtain ⟨ξ', hξ'_eq, hξ'_b⟩ := hstep
  refine ⟨ξ', hξ'_eq, ?_⟩
  have hlin_diff : ξ' - (1 - Ln * H) *ᵥ ξ = (ξ' - (ξ + ζ)) + Ln *ᵥ ρ := by
    have h1 : (1 - Ln * H) *ᵥ ξ = ξ - Ln *ᵥ (H *ᵥ ξ) := by rw [sub_mulVec, one_mulVec, mulVec_mulVec]
    have h2 : Ln *ᵥ ρ = ζ + Ln *ᵥ (H *ᵥ ξ) := by simp [ρ, ζ, mulVec_add]
    rw [h1, h2]; abel
  rw [hlin_diff]
  have hLnρ : ‖Ln *ᵥ ρ‖ ≤ ML * Ckn * Cinn * ‖ξ‖ ^ 2 := by
    have h1 := hmul_norm Ln ρ
    have h2 : frob Ln * Real.sqrt ((K * N : ℕ) : ℝ) ≤ ML * Ckn := by
      have : Real.sqrt ((K * N : ℕ) : ℝ) ≤ Ckn := by dsimp [Ckn]; linarith
      exact mul_le_mul hLn this (Real.sqrt_nonneg _) (le_of_lt hML)
    calc ‖Ln *ᵥ ρ‖ ≤ (frob Ln * Real.sqrt ((K * N : ℕ) : ℝ)) * ‖ρ‖ := h1
      _ ≤ (ML * Ckn) * (Cinn * ‖ξ‖ ^ 2) := mul_le_mul h2 hρ_le (norm_nonneg _) (by positivity)
      _ = ML * Ckn * Cinn * ‖ξ‖ ^ 2 := by ring
  calc ‖(ξ' - (ξ + ζ)) + Ln *ᵥ ρ‖
      ≤ ‖ξ' - (ξ + ζ)‖ + ‖Ln *ᵥ ρ‖ := norm_add_le _ _
    _ ≤ Cbch * (‖ξ‖ + ‖ζ‖) ^ 2 + ML * Ckn * Cinn * ‖ξ‖ ^ 2 := add_le_add hξ'_b hLnρ
    _ ≤ Cbch * ((1 + Kζ) * ‖ξ‖) ^ 2 + ML * Ckn * Cinn * ‖ξ‖ ^ 2 := by
        have hsum : ‖ξ‖ + ‖ζ‖ ≤ (1 + Kζ) * ‖ξ‖ := by linarith
        have hsq := pow_le_pow_left₀ (by positivity) hsum 2
        exact add_le_add_left (mul_le_mul_of_nonneg_left hsq (le_of_lt hCbch)) _
    _ = Cr * ‖ξ‖ ^ 2 := by dsimp [Cr]; ring
