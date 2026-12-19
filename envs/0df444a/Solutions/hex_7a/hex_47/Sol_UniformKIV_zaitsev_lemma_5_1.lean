-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:28:43.972722+00:00
-- url     : https://prove2.me/submissions/4540bed9-93aa-41a8-9ba9-b392c0c83017
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity
import Theorems.hex_16.hex_89.Thm_UniformKIV_zaitsev_lemma_2_1
import Theorems.hex_ec.hex_7f.Thm_UniformKIV_zaitsev_lemma_3_2
import Theorems.hex_23.hex_9b.Thm_UniformKIV_zaitsev_lemma_4_1
import Theorems.hex_9d.hex_ec.Thm_UniformKIV_smoothDensity_tilt
import Theorems.hex_94.hex_c0.Thm_UniformKIV_smoothDensity_shift


-- ===== Z21A =====

open MeasureTheory UniformKIV

namespace Z21

lemma intg {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin k) → F} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) a).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (hb.mono fun y hy => hC y (mem_closedBall_zero_iff.2 hy))

lemma cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : α → ℝ}
    (hf : Integrable (fun x => f x * f x) μ) (hh : Integrable (fun x => h x * h x) μ)
    (hfh : Integrable (fun x => f x * h x) μ) :
    |∫ x, f x * h x ∂μ| ≤ Real.sqrt (∫ x, f x * f x ∂μ) * Real.sqrt (∫ x, h x * h x ∂μ) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => mul_self_nonneg _)]
  apply Real.abs_le_sqrt
  have key : ∀ t : ℝ, 0 ≤ (∫ x, h x * h x ∂μ) * (t * t) + (-2 * ∫ x, f x * h x ∂μ) * t +
      ∫ x, f x * f x ∂μ := by
    intro t
    have e : ∀ x, (f x - t * h x) * (f x - t * h x) =
        f x * f x + (-2 * t) * (f x * h x) + (t * t) * (h x * h x) := fun x => by ring
    have : ∫ x, (f x - t * h x) * (f x - t * h x) ∂μ = (∫ x, h x * h x ∂μ) * (t * t) +
        (-2 * ∫ x, f x * h x ∂μ) * t + ∫ x, f x * f x ∂μ := by
      simp_rw [e]
      have i1 : Integrable (fun x => f x * f x + -2 * t * (f x * h x)) μ := hf.add (hfh.const_mul _)
      rw [integral_add i1 (hh.const_mul _), integral_add hf (hfh.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← this]; exact integral_nonneg fun x => mul_self_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

lemma inner_eq_sum {k : ℕ} (u z : EuclideanSpace ℝ (Fin k)) : inner ℝ u z = ∑ i, u i * z i := by
  simp [PiLp.inner_apply, mul_comm]

lemma qf_eq {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (G : EuclideanSpace ℝ (Fin k) → ℝ)
    (m u w : EuclideanSpace ℝ (Fin k))
    (hi : ∀ i j, Integrable (fun y : EuclideanSpace ℝ (Fin k) => G y * ((y i - m i) * (y j - m j))) μ) :
    quadForm (fun i j => ∫ y, G y * ((y i - m i) * (y j - m j)) ∂μ) u w =
      ∫ y, G y * (inner ℝ u (y - m) * inner ℝ w (y - m)) ∂μ := by
  have e : ∀ y : EuclideanSpace ℝ (Fin k), G y * (inner ℝ u (y - m) * inner ℝ w (y - m)) =
      ∑ i, ∑ j, (u i * w j) * (G y * ((y i - m i) * (y j - m j))) := by
    intro y
    rw [inner_eq_sum, inner_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

lemma tilt_integral {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin k) → F) :
    ∫ y, f y ∂(tilt ν v) =
      ∫ y, (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) • f y ∂ν := by
  unfold tilt
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin k) =>
      Real.toNNReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) :=
    (continuous_real_toNNReal.comp (by fun_prop)).measurable
  rw [show (fun y : EuclideanSpace ℝ (Fin k) =>
      ENNReal.ofReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν)) =
      fun y => ((Real.toNNReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) : NNReal) :
        ENNReal) from rfl]
  rw [integral_withDensity_eq_integral_smul hm]
  congr 1; ext y
  rw [NNReal.smul_def, Real.coe_toNNReal _
    (div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le))]

lemma exp3 (x : ℝ) (hx : |x| ≤ 1) : |Real.exp x - 1 - x - x * x / 2| ≤ |x| * (x * x) := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  rw [show Real.exp x - 1 - x - x * x / 2 = Real.exp x - ∑ m ∈ Finset.range 3, x ^ m / m.factorial by
    simp [Finset.sum_range_succ, Nat.factorial]; ring]
  refine h.trans ?_
  have e1 : |x| ^ 3 = |x| * (x * x) := by
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ = |x| * (x * x) := by rw [sq_abs]; ring
  rw [e1]; norm_num [Nat.factorial]
  have : 0 ≤ |x| * (x * x) := mul_nonneg (abs_nonneg x) (mul_self_nonneg x)
  linarith

end Z21


-- ===== Z61A =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z61

lemma qf_sum {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm M u w = ∑ i, ∑ j, u i * M i j * w j := by
  simp [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Variational comparison of inverse quadratic forms. -/
lemma qf_inv_le {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (hBs : B.IsSymm)
    (hB : ∀ u, 0 ≤ quadForm B u u) (hBd : IsUnit B.det) (hAd : IsUnit A.det) {lam : ℝ}
    (hl : 0 < lam) (hAB : ∀ u, lam * quadForm B u u ≤ quadForm A u u)
    (x : EuclideanSpace ℝ (Fin k)) :
    quadForm A⁻¹ x x ≤ lam⁻¹ * quadForm B⁻¹ x x := by
  set X := WithLp.ofLp x
  set y := A⁻¹ *ᵥ X with hy
  set z := B⁻¹ *ᵥ X with hz
  have hAy : A *ᵥ y = X := by rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAd, Matrix.one_mulVec]
  have hBz : B *ᵥ z = X := by rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBd, Matrix.one_mulVec]
  have e1 : quadForm A⁻¹ x x = X ⬝ᵥ y := rfl
  have e2 : quadForm B⁻¹ x x = X ⬝ᵥ z := rfl
  have h1 := hAB (WithLp.toLp 2 y)
  have eA : quadForm A (WithLp.toLp 2 y) (WithLp.toLp 2 y) = y ⬝ᵥ X := by
    show y ⬝ᵥ (A *ᵥ y) = _; rw [hAy]
  have eB : quadForm B (WithLp.toLp 2 y) (WithLp.toLp 2 y) = y ⬝ᵥ (B *ᵥ y) := rfl
  rw [eA, eB] at h1
  have h2 := hB (WithLp.toLp 2 (lam • y - z))
  have hsym : z ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ X := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBs.eq, hBz, dotProduct_comm]
  have eq2 : quadForm B (WithLp.toLp 2 (lam • y - z)) (WithLp.toLp 2 (lam • y - z)) =
      lam ^ 2 * (y ⬝ᵥ (B *ᵥ y)) - 2 * lam * (y ⬝ᵥ X) + X ⬝ᵥ z := by
    show (lam • y - z) ⬝ᵥ (B *ᵥ (lam • y - z)) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hBz, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym,
      dotProduct_comm z X, dotProduct_comm y X]
    simp only [smul_eq_mul]; ring
  rw [eq2] at h2
  rw [e1, e2, dotProduct_comm X y]
  have h3 : lam * (lam * (y ⬝ᵥ (B *ᵥ y))) ≤ lam * (y ⬝ᵥ X) := mul_le_mul_of_nonneg_left h1 hl.le
  have h4 : lam * (y ⬝ᵥ X) ≤ X ⬝ᵥ z := by nlinarith
  rw [le_inv_mul_iff₀ hl]; exact h4

lemma inv_last {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hA : IsUnit A.det) :
    A⁻¹ (Fin.last m) (Fin.last m) =
      (A.submatrix Fin.castSucc Fin.castSucc).det / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
    Matrix.det_succ_row (A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)) (Fin.last m),
    Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin m, A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1) (Fin.last m)
      (Fin.castSucc i) = 0 := fun i => by
    simp [Matrix.updateRow_self, Pi.single_apply, (Fin.castSucc_lt_last i).ne]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Matrix.updateRow_self,
    Pi.single_eq_same, mul_one, Fin.succAbove_last, Fin.val_last]
  have h2 : (A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)).submatrix Fin.castSucc
      Fin.castSucc = A.submatrix Fin.castSucc Fin.castSucc := by
    ext i j; simp [Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne]
  rw [h2, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, Ring.inverse_eq_inv', smul_eq_mul,
    div_eq_inv_mul]

lemma qf_snoc0 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    quadForm M (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0)) =
      quadForm (M.submatrix Fin.castSucc Fin.castSucc) u u := by
  rw [qf_sum, qf_sum, Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_castSucc]

lemma qf_last {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) :
    quadForm M (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t)) =
      t ^ 2 * M (Fin.last m) (Fin.last m) := by
  rw [qf_sum, Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_castSucc]; ring

lemma qf_diag {k : ℕ} (d : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    quadForm (Matrix.diagonal d) x x = ∑ i, d i * x i ^ 2 := by
  rw [qf_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp [Matrix.diagonal_apply_eq]; ring

lemma inv_diag {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; simp [hd i]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma isUnit_det_of_pd {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) {s : ℝ} (hs : 0 < s)
    (hM : ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm M u u) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := hM (WithLp.toLp 2 v)
  have h2 : quadForm M (WithLp.toLp 2 v) (WithLp.toLp 2 v) = 0 := by
    show v ⬝ᵥ (M *ᵥ v) = 0; rw [hv, dotProduct_zero]
  have h3 : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ := by
    rw [norm_pos_iff]; intro h; apply hv0
    have := congrArg WithLp.ofLp h; simpa using this
  rw [h2] at h1
  have : 0 < s * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
  linarith

lemma qf_add_smul_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm (A + c • (1 : Matrix (Fin k) (Fin k) ℝ)) u u = quadForm A u u + c * ‖u‖ ^ 2 := by
  have e : quadForm (A + c • (1 : Matrix (Fin k) (Fin k) ℝ)) u u =
      quadForm A u u + quadForm (Matrix.diagonal fun _ => c) u u := by
    simp only [quadForm, Matrix.add_mulVec, dotProduct_add]
    congr 2
    rw [show c • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal fun _ => c by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply_ne, Matrix.diagonal_apply_ne]]
  rw [e, qf_diag, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp [Real.norm_eq_abs, sq_abs]

lemma smoothCov_isSymm {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (β : ℝ) :
    (smoothCov ν β).IsSymm := by
  unfold smoothCov
  refine Matrix.IsSymm.add ?_ (Matrix.isSymm_one.smul _)
  ext i j
  simp only [Matrix.transpose_apply, covMat]
  congr 1; funext y; ring

lemma det_pos_of_pd {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hs : M.IsSymm) {s : ℝ} (hs0 : 0 < s)
    (hM : ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm M u u) : 0 < M.det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · show Mᴴ = M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs
  · have h1 := hM (WithLp.toLp 2 x)
    have h3 : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k))‖ := by
      rw [norm_pos_iff]; intro h; apply hx
      have := congrArg WithLp.ofLp h; simpa using this
    have h2 : quadForm M (WithLp.toLp 2 x) (WithLp.toLp 2 x) = star x ⬝ᵥ (M *ᵥ x) := by
      simp [quadForm]
    have : 0 < s * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
    linarith

lemma qf_diag2 {k : ℕ} (d : Fin k → ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm (Matrix.diagonal d) u w = ∑ i, d i * u i * w i := by
  rw [qf_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp [Matrix.diagonal_apply_eq]; left; ring

end Z61


-- ===== Z61B =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z61

lemma coord_integral {k : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin k)} (hf : Integrable f μ) (i : Fin k) :
    (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ :=
  (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) hf).symm

lemma tilt_prob {k : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ y ∂ρ, ‖y‖ ≤ a) (v : EuclideanSpace ℝ (Fin k)) : IsProbabilityMeasure (tilt ρ v) := by
  constructor
  have iE : Integrable (fun y => Real.exp (inner ℝ v y)) ρ := Z21.intg hb (by fun_prop)
  have hM : 0 < ∫ y, Real.exp (inner ℝ v y) ∂ρ := integral_exp_pos iE
  unfold tilt
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (iE.div_const _)
      (Filter.Eventually.of_forall fun y => div_nonneg (Real.exp_pos _).le hM.le),
    integral_div, div_self hM.ne', ENNReal.ofReal_one]

lemma tilt_bound {k : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin k))) {a : ℝ}
    (hb : ∀ᵐ y ∂ρ, ‖y‖ ≤ a) (v : EuclideanSpace ℝ (Fin k)) : ∀ᵐ y ∂(tilt ρ v), ‖y‖ ≤ a := by
  unfold tilt
  exact (withDensity_absolutelyContinuous _ _).ae_le hb

lemma ae_map_le {k l : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k)))
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)} (hf : Continuous f) {b : ℝ}
    (h : ∀ᵐ y ∂ν, ‖f y‖ ≤ b) : ∀ᵐ z ∂(ν.map f), ‖z‖ ≤ b := by
  rw [ae_map_iff hf.measurable.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  exact h

lemma meanVec_norm {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) : ‖meanVec ν‖ ≤ a := by
  unfold meanVec
  have := norm_integral_le_of_norm_le_const (μ := ν) hb
  simpa using this

/-- Facts about the centred law. -/
lemma center_facts {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) :
    IsProbabilityMeasure (ν.map fun y => y - meanVec ν) ∧
    (∀ᵐ z ∂(ν.map fun y => y - meanVec ν), ‖z‖ ≤ 2 * a) ∧
    ∫ z, z ∂(ν.map fun y => y - meanVec ν) = 0 ∧
    covMat (ν.map fun y => y - meanVec ν) = covMat ν := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin k) => y - meanVec ν := by fun_prop
  have hm := meanVec_norm ν hb
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin k) => y) ν := Z21.intg hb continuous_id
  have h0 : ∫ z, z ∂(ν.map fun y => y - meanVec ν) = 0 := by
    rw [integral_map hc.measurable.aemeasurable (by fun_prop), integral_sub hint (integrable_const _)]
    simp [meanVec]
  refine ⟨Measure.isProbabilityMeasure_map hc.measurable.aemeasurable, ?_, h0, ?_⟩
  · refine ae_map_le ν hc (hb.mono fun y hy => ?_)
    calc ‖y - meanVec ν‖ ≤ ‖y‖ + ‖meanVec ν‖ := norm_sub_le _ _
      _ ≤ 2 * a := by linarith
  · have hm0 : meanVec (ν.map fun y => y - meanVec ν) = 0 := h0
    ext i j
    unfold covMat
    rw [hm0, integral_map hc.measurable.aemeasurable (by fun_prop)]
    simp

lemma norm_init_le {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖(WithLp.toLp 2 (Fin.init (WithLp.ofLp y)) : EuclideanSpace ℝ (Fin m))‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.init]
  have : 0 ≤ ‖y (Fin.last m)‖ ^ 2 := sq_nonneg _
  simp; positivity

/-- Facts about the projection onto the first `m` coordinates. -/
lemma proj_facts {m : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) :
    IsProbabilityMeasure (ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) ∧
    (∀ᵐ z ∂(ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))), ‖z‖ ≤ a) ∧
    ∫ z, z ∂(ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) = 0 ∧
    covMat (ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) =
      (covMat ν).submatrix Fin.castSucc Fin.castSucc := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      WithLp.toLp 2 (Fin.init (WithLp.ofLp y)) := by fun_prop
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin (m + 1)) => y) ν := Z21.intg hb continuous_id
  have hP0 : ∫ z, z ∂(ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) = 0 := by
    rw [integral_map hc.measurable.aemeasurable (by fun_prop)]
    ext j
    rw [coord_integral (Z21.intg hb hc)]
    have := coord_integral hint (Fin.castSucc j)
    rw [h0] at this
    simpa [Fin.init] using this.symm
  refine ⟨Measure.isProbabilityMeasure_map hc.measurable.aemeasurable, ?_, hP0, ?_⟩
  · refine ae_map_le ν hc (hb.mono fun y hy => le_trans ?_ hy)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.init, PiLp.toLp_apply]
    have : 0 ≤ ‖y (Fin.last m)‖ ^ 2 := sq_nonneg _
    simp; positivity
  · have hm0 : meanVec (ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) = 0 := hP0
    have hm0' : meanVec ν = 0 := h0
    ext i j
    unfold covMat
    rw [hm0, hm0', integral_map hc.measurable.aemeasurable (by fun_prop)]
    simp [Fin.init]
    rfl

lemma qf_nonneg {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (u : EuclideanSpace ℝ (Fin k)) : 0 ≤ quadForm (covMat ν) u u := by
  have h := Z21.qf_eq ν (fun _ => 1) (meanVec ν) u u (fun i j => Z21.intg hb (by fun_prop))
  simp only [one_mul] at h
  unfold covMat; rw [h]
  exact integral_nonneg fun y => mul_self_nonneg _

lemma cov_diag {k : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin k))) (h0 : ∫ y, y ∂ρ = 0)
    (hoff : ∀ i j : Fin k, i ≠ j → ∫ x, x i * x j ∂ρ = 0) :
    covMat ρ = Matrix.diagonal fun i => ∫ x, x i ^ 2 ∂ρ := by
  have hm : meanVec ρ = 0 := h0
  ext i j
  unfold covMat; rw [hm]
  by_cases hij : i = j
  · subst hij; simp [sq]
  · rw [Matrix.diagonal_apply_ne _ hij]; simpa using hoff i j hij

lemma inner_snoc0 {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v) 0)) y =
      inner ℝ v (WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) := by
  rw [Z21.inner_eq_sum, Z21.inner_eq_sum, Fin.sum_univ_castSucc]
  simp [Fin.init]

lemma tilt_proj_mean {m : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ]
    {a : ℝ} (hb : ∀ᵐ y ∂ρ, ‖y‖ ≤ a) (v : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (Fin.init (WithLp.ofLp
      (meanVec (tilt ρ (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v) 0)))))) =
      meanVec (tilt (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) v) := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      WithLp.toLp 2 (Fin.init (WithLp.ofLp y)) := by fun_prop
  set V := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v) 0) with hV
  have := tilt_prob ρ hb V
  have : IsProbabilityMeasure (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) :=
    Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  have hb' : ∀ᵐ z ∂(ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))), ‖z‖ ≤ a :=
    ae_map_le ρ hc (hb.mono fun y hy => le_trans (norm_init_le y) hy)
  have := tilt_prob _ hb' v
  ext j
  unfold meanVec
  simp only [PiLp.toLp_apply, Fin.init]
  rw [coord_integral (Z21.intg (f := fun y : EuclideanSpace ℝ (Fin (m + 1)) => y)
      (tilt_bound ρ hb V) continuous_id),
    coord_integral (Z21.intg (f := fun y : EuclideanSpace ℝ (Fin m) => y)
      (tilt_bound _ hb' v) continuous_id)]
  rw [Z21.tilt_integral, Z21.tilt_integral, integral_map hc.measurable.aemeasurable (by fun_prop)]
  have hM : ∫ z, Real.exp (inner ℝ v z) ∂(ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) =
      ∫ y, Real.exp (inner ℝ V y) ∂ρ := by
    rw [integral_map hc.measurable.aemeasurable (by fun_prop)]
    simp_rw [hV, inner_snoc0]
  rw [hM]
  congr 1; funext y
  simp only [smul_eq_mul, hV, inner_snoc0]
  rfl

end Z61


-- ===== Z32A =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z32

/-- The moment generating function `v ↦ ∫ e^{⟨v,y⟩} dν`. -/
noncomputable def Mf {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ y, Real.exp (inner ℝ v y) ∂ν

/-- The saddle-point objective `g(h) = n log M(h/√n) + β²‖h‖²/2 - ⟨h,x⟩`. -/
noncomputable def gfun {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (n : ℕ) (β : ℝ)
    (x h : EuclideanSpace ℝ (Fin k)) : ℝ :=
  n * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) + β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h x

lemma exp_bound {k : ℕ} {a B : ℝ} (ha : 0 ≤ a) (v y : EuclideanSpace ℝ (Fin k)) (hv : ‖v‖ ≤ B)
    (hy : ‖y‖ ≤ a) : Real.exp (inner ℝ v y) ≤ Real.exp (B * a) := by
  apply Real.exp_le_exp.2
  calc inner ℝ v y ≤ ‖v‖ * ‖y‖ := real_inner_le_norm v y
    _ ≤ B * a := mul_le_mul hv hy (norm_nonneg _) (le_trans (norm_nonneg _) hv)

lemma Mf_pos {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (v : EuclideanSpace ℝ (Fin k)) : 0 < Mf ν v :=
  integral_exp_pos (Z21.intg hb (by fun_prop))

lemma Mf_zero {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] :
    Mf ν 0 = 1 := by
  simp [Mf]

lemma Mf_cont {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) : Continuous (Mf ν) := by
  rw [continuous_iff_continuousAt]
  intro v0
  have hc : ContinuousOn (fun v => ∫ y, Real.exp (inner ℝ v y) ∂ν) (Metric.closedBall v0 1) := by
    refine continuousOn_of_dominated (bound := fun _ => Real.exp ((‖v0‖ + 1) * a)) ?_ ?_ ?_ ?_
    · intro v _; exact (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin k) =>
        Real.exp (inner ℝ v y)).aestronglyMeasurable
    · intro v hv
      filter_upwards [hb] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine exp_bound ha v y ?_ hy
      have := Metric.mem_closedBall.1 hv
      calc ‖v‖ = ‖v0 + (v - v0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖v0‖ + ‖v - v0‖ := norm_add_le _ _
        _ ≤ ‖v0‖ + 1 := by rw [← dist_eq_norm]; linarith
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun y =>
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin k) =>
          Real.exp (inner ℝ v y)).continuousOn
  exact hc.continuousAt (Metric.closedBall_mem_nhds v0 one_pos)

lemma Mf_deriv {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (v w : EuclideanSpace ℝ (Fin k)) :
    HasDerivAt (fun s : ℝ => Mf ν (v + s • w))
      (∫ y, Real.exp (inner ℝ v y) * inner ℝ w y ∂ν) 0 := by
  have hlin : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin k)),
      inner ℝ (v + s • w) y = inner ℝ v y + s * inner ℝ w y := by
    intro s y; rw [inner_add_left, real_inner_smul_left]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := (0 : ℝ))
    (F := fun s y => Real.exp (inner ℝ (v + s • w) y))
    (F' := fun s y => Real.exp (inner ℝ (v + s • w) y) * inner ℝ w y)
    (bound := fun _ => Real.exp ((‖v‖ + ‖w‖) * a) * (‖w‖ * a))
    (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun s => (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin k) =>
        Real.exp (inner ℝ (v + s • w) y)).aestronglyMeasurable)
    (Z21.intg hb (by fun_prop))
    ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin k) =>
        Real.exp (inner ℝ (v + (0 : ℝ) • w) y) * inner ℝ w y).aestronglyMeasurable)
    (by
      filter_upwards [hb] with y hy
      intro s hs
      have hs1 : |s| < 1 := by simpa using hs
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      apply mul_le_mul _ _ (abs_nonneg _) (Real.exp_pos _).le
      · refine exp_bound ha _ y ?_ hy
        calc ‖v + s • w‖ ≤ ‖v‖ + ‖s • w‖ := norm_add_le _ _
          _ = ‖v‖ + |s| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖v‖ + ‖w‖ := by nlinarith [norm_nonneg w]
      · calc |inner ℝ w y| ≤ ‖w‖ * ‖y‖ := abs_real_inner_le_norm w y
          _ ≤ ‖w‖ * a := mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    (integrable_const _)
    (Filter.Eventually.of_forall fun y s _ => by
      have h1 : HasDerivAt (fun s : ℝ => inner ℝ v y + s * inner ℝ w y) (inner ℝ w y) s := by
        simpa using ((hasDerivAt_id s).mul_const (inner ℝ w y)).const_add (inner ℝ v y)
      have h2 := h1.exp
      simp only [hlin]
      exact h2)
  have e : (fun s : ℝ => Mf ν (v + s • w)) = fun s => ∫ y, Real.exp (inner ℝ (v + s • w) y) ∂ν := rfl
  rw [e]
  have k2 := key.2
  simp only [zero_smul, add_zero] at k2
  exact k2

lemma inner_mean_tilt {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (v u : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (meanVec (tilt ν v)) u = (∫ y, Real.exp (inner ℝ v y) * inner ℝ u y ∂ν) / Mf ν v := by
  have := Z61.tilt_prob ν hb v
  have hbt := Z61.tilt_bound ν hb v
  unfold meanVec
  rw [real_inner_comm, ← integral_inner (Z21.intg hbt (by fun_prop)), Z21.tilt_integral]
  rw [div_eq_mul_inv, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [real_inner_smul_right, Mf]
  ring

lemma g_deriv {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (n : ℕ) (hn : 1 ≤ n) (β : ℝ)
    (x h u : EuclideanSpace ℝ (Fin k)) :
    HasDerivAt (fun s : ℝ => gfun ν n β x (h + s • u))
      (Real.sqrt n * inner ℝ (meanVec (tilt ν ((Real.sqrt n)⁻¹ • h))) u + β ^ 2 * inner ℝ h u -
        inner ℝ u x) 0 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hv : ∀ s : ℝ, (Real.sqrt n)⁻¹ • (h + s • u) =
      (Real.sqrt n)⁻¹ • h + s • ((Real.sqrt n)⁻¹ • u) := by
    intro s; rw [smul_add, smul_comm]
  have hM := Mf_deriv ν ha hb ((Real.sqrt n)⁻¹ • h) ((Real.sqrt n)⁻¹ • u)
  have hMpos := Mf_pos ν hb ((Real.sqrt n)⁻¹ • h)
  have hM0 : Mf ν ((Real.sqrt n)⁻¹ • h + (0 : ℝ) • ((Real.sqrt n)⁻¹ • u)) ≠ 0 := by
    simpa using hMpos.ne'
  have hlog := (hM.log hM0).const_mul (n : ℝ)
  have hpath : HasDerivAt (fun s : ℝ => h + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add h
  have hnorm := (hpath.norm_sq).const_mul (β ^ 2 / 2)
  have hinner : HasDerivAt (fun s : ℝ => inner ℝ (h + s • u) x) (inner ℝ u x) 0 := by
    have e : (fun s : ℝ => inner ℝ (h + s • u) x) = fun s => inner ℝ h x + s * inner ℝ u x := by
      funext s; rw [inner_add_left, real_inner_smul_left]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ u x)).const_add (inner ℝ h x)
  have hall := (hlog.add hnorm).sub hinner
  have efun : (fun s : ℝ => gfun ν n β x (h + s • u)) =
      (fun s => (n : ℝ) * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h + s • ((Real.sqrt n)⁻¹ • u))) +
        β ^ 2 / 2 * ‖h + s • u‖ ^ 2 - inner ℝ (h + s • u) x) := by
    funext s; unfold gfun; rw [hv]; ring
  rw [efun]
  refine hall.congr_deriv ?_
  rw [inner_mean_tilt ν hb]
  have hI : ∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) * inner ℝ ((Real.sqrt n)⁻¹ • u) y ∂ν =
      (Real.sqrt n)⁻¹ * ∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) * inner ℝ u y ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [real_inner_smul_left]; ring
  rw [hI]
  simp only [zero_smul, add_zero]
  have hn2 : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hnpos.le).symm
  generalize Real.sqrt (n : ℝ) = r at hn2 hsn ⊢
  rw [hn2]
  field_simp

end Z32


-- ===== Z32B =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z32

lemma qf_symm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hs : M.IsSymm) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm M u w = quadForm M w u := by
  rw [Z61.qf_sum, Z61.qf_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : M j i = M i j := by
    have := congrFun (congrFun hs.eq i) j
    simpa [Matrix.transpose_apply] using this
  rw [e]; ring

lemma qf_sub_left {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u w z : EuclideanSpace ℝ (Fin k)) :
    quadForm M (u - w) z = quadForm M u z - quadForm M w z := by
  simp [quadForm, sub_dotProduct]

lemma qf_sub_right {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u w z : EuclideanSpace ℝ (Fin k)) :
    quadForm M z (u - w) = quadForm M z u - quadForm M z w := by
  simp [quadForm, Matrix.mulVec_sub, dotProduct_sub]

lemma qf_zero_left {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    quadForm M 0 w = 0 := by simp [quadForm]

lemma qf_zero_right {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    quadForm M w 0 = 0 := by simp [quadForm]

lemma qf_cs {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hs : M.IsSymm)
    (hpsd : ∀ u, 0 ≤ quadForm M u u) (u w : EuclideanSpace ℝ (Fin k)) :
    |quadForm M u w| ≤ Real.sqrt (quadForm M u u) * Real.sqrt (quadForm M w w) := by
  have hq : ∀ t : ℝ, 0 ≤ quadForm M w w * (t * t) + 2 * quadForm M u w * t + quadForm M u u := by
    intro t
    have h := hpsd (u + t • w)
    have e : quadForm M (u + t • w) (u + t • w) =
        quadForm M w w * (t * t) + 2 * quadForm M u w * t + quadForm M u u := by
      have e1 : quadForm M (u + t • w) (u + t • w) = quadForm M u u + t * quadForm M u w +
          t * quadForm M w u + t * t * quadForm M w w := by
        simp [quadForm, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct]; ring
      rw [e1, qf_symm hs w u]; ring
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  rw [← Real.sqrt_mul (hpsd u)]
  apply Real.abs_le_sqrt
  nlinarith

lemma qf_add_smul_one2 {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm (A + c • (1 : Matrix (Fin k) (Fin k) ℝ)) u w = quadForm A u w + c * inner ℝ u w := by
  rw [Z21.inner_eq_sum]
  simp only [quadForm, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  congr 1

/-- The vector `D⁻¹ x`. -/
lemma inv_vec {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : IsUnit D.det) (x : EuclideanSpace ℝ (Fin k)) :
    (∀ u, quadForm D u (WithLp.toLp 2 (D⁻¹ *ᵥ WithLp.ofLp x)) = inner ℝ u x) ∧
    quadForm D (WithLp.toLp 2 (D⁻¹ *ᵥ WithLp.ofLp x)) (WithLp.toLp 2 (D⁻¹ *ᵥ WithLp.ofLp x)) =
      quadForm D⁻¹ x x := by
  have hDw : D *ᵥ (D⁻¹ *ᵥ WithLp.ofLp x) = WithLp.ofLp x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD, Matrix.one_mulVec]
  refine ⟨fun u => ?_, ?_⟩
  · unfold quadForm; rw [WithLp.ofLp_toLp, hDw, Z21.inner_eq_sum]; rfl
  · unfold quadForm; rw [WithLp.ofLp_toLp, hDw, dotProduct_comm]

lemma qf_smul2 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm M u (c • w) = c * quadForm M u w := by
  simp [quadForm, Matrix.mulVec_smul, dotProduct_smul]

/-- Abstract interior-minimiser lemma. -/
lemma interior_min {k : ℕ} (q g : EuclideanSpace ℝ (Fin k) → ℝ) (R2 : ℝ) (hq : Continuous q)
    (hg : Continuous g) (hcomp : IsCompact {h | q h ≤ R2}) (hq0 : q 0 < R2)
    (hbd : ∀ h, q h = R2 → g 0 ≤ g h) :
    ∃ h, q h < R2 ∧ ∀ u, IsLocalMin (fun s : ℝ => g (h + s • u)) 0 := by
  obtain ⟨h0, hmem, hmin⟩ := hcomp.exists_isMinOn ⟨0, hq0.le⟩ hg.continuousOn
  have hmin' : ∃ h, q h < R2 ∧ ∀ h', q h' ≤ R2 → g h ≤ g h' := by
    rcases lt_or_eq_of_le (show q h0 ≤ R2 from hmem) with hlt | heq
    · exact ⟨h0, hlt, fun h' hh' => hmin hh'⟩
    · exact ⟨0, hq0, fun h' hh' => le_trans (hbd h0 heq) (hmin hh')⟩
  obtain ⟨h, hlt, hm⟩ := hmin'
  refine ⟨h, hlt, fun u => ?_⟩
  have hc : Continuous fun s : ℝ => q (h + s • u) := hq.comp (by fun_prop)
  have hev : ∀ᶠ s in nhds (0 : ℝ), q (h + s • u) < R2 := by
    have := hc.continuousAt (x := 0)
    simp only [ContinuousAt, zero_smul, add_zero] at this
    exact this (Iio_mem_nhds hlt)
  filter_upwards [hev] with s hs
  simp only [zero_smul, add_zero]
  exact hm _ hs.le

lemma qf_cont {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Continuous fun h : EuclideanSpace ℝ (Fin k) =>
    quadForm M h h := by
  have : (fun h : EuclideanSpace ℝ (Fin k) => quadForm M h h) =
      fun h => ∑ i, ∑ j, h i * M i j * h j := by funext h; exact Z61.qf_sum M h h
  rw [this]; fun_prop

end Z32


-- ===== Z61C =====

namespace Z61

lemma sqrt_split (m : ℕ) {dD dD' κ : ℝ} (hdD : 0 < dD) (hκ : 0 < κ) (hdet : dD' = κ * dD) :
    Real.sqrt ((2 * Real.pi) ^ (m + 1) * dD) =
      Real.sqrt ((2 * Real.pi) ^ m * dD') * Real.sqrt (2 * Real.pi) / Real.sqrt κ := by
  have hdD' : 0 < dD' := by rw [hdet]; positivity
  rw [eq_div_iff (Real.sqrt_pos.2 hκ).ne', ← Real.sqrt_mul (by positivity) κ,
    ← Real.sqrt_mul (by positivity) (2 * Real.pi), hdet]
  congr 1; ring

lemma final_upper {K pt p0 dD dD' κ s2 t Q E1 E2 E ε : ℝ} (m : ℕ) (hK : 0 < K) (hdD : 0 < dD)
    (hdD' : 0 < dD') (hs2 : 0 < s2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hQ : Q = t ^ 2 * κ)
    (hdet : dD' = κ * dD) (hk1 : 1 ≤ (1 + ε) * (κ * s2)) (hk2 : (1 - ε) * (κ * s2) ≤ 1)
    (hpt : pt ≤ Real.exp (-Q / 2 + E1) / Real.sqrt ((2 * Real.pi) ^ (m + 1) * dD))
    (hp0 : Real.exp (-E2) / Real.sqrt ((2 * Real.pi) ^ m * dD') ≤ p0)
    (hE : ε + ε * (t ^ 2 / s2) + E1 + E2 ≤ E) :
    K * pt ≤ K * p0 * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
      Real.exp (-t ^ 2 / (2 * s2) + E) := by
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith [mul_nonpos_iff.2 (Or.inr ⟨h, hdD.le⟩)]
  have hG : 0 < Real.sqrt ((2 * Real.pi) ^ m * dD') := Real.sqrt_pos.2 (by positivity)
  have h2π : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hss : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  rw [sqrt_split m hdD hκ hdet] at hpt
  set G := Real.sqrt ((2 * Real.pi) ^ m * dD')
  -- √(κ s2) ≤ e^ε
  have hks : Real.sqrt κ * Real.sqrt s2 ≤ Real.exp ε := by
    rw [← Real.sqrt_mul hκ.le, Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add]
    have h1 : 1 + (ε + ε) ≤ Real.exp (ε + ε) := by linarith [Real.add_one_le_exp (ε + ε)]
    have h3 : (1 - ε) * (1 + (ε + ε)) ≥ 1 := by nlinarith
    have h4 : 0 ≤ 1 - ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h4, mul_nonneg h4 (Real.exp_pos (ε + ε)).le]
  -- exponent comparison
  have hexp : -Q / 2 + E1 + ε ≤ -E2 + (-t ^ 2 / (2 * s2) + E) := by
    have : -Q / 2 ≤ -t ^ 2 / (2 * s2) + ε * (t ^ 2 / s2) := by
      rw [hQ]
      have hk3 : (1 - ε) / s2 ≤ κ := by
        rw [div_le_iff₀ hs2]; nlinarith
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have : t ^ 2 * ((1 - ε) / s2) ≤ t ^ 2 * κ := mul_le_mul_of_nonneg_left hk3 ht2
      have e : t ^ 2 * ((1 - ε) / s2) = t ^ 2 / s2 - ε * (t ^ 2 / s2) := by field_simp
      have e2 : -t ^ 2 / (2 * s2) = -(t ^ 2 / s2) / 2 := by field_simp
      have : 0 ≤ ε * (t ^ 2 / s2) := by positivity
      rw [e2]; linarith
    linarith
  calc K * pt ≤ K * (Real.exp (-Q / 2 + E1) / (G * Real.sqrt (2 * Real.pi) / Real.sqrt κ)) :=
        mul_le_mul_of_nonneg_left hpt hK.le
    _ = K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          (Real.exp (-Q / 2 + E1) * (Real.sqrt κ * Real.sqrt s2)) := by
        field_simp
    _ ≤ K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          (Real.exp (-Q / 2 + E1) * Real.exp ε) := by gcongr
    _ = K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ * Real.exp (-Q / 2 + E1 + ε) := by
        rw [← Real.exp_add]
    _ ≤ K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (-E2 + (-t ^ 2 / (2 * s2) + E)) := by gcongr
    _ = K * (Real.exp (-E2) / G) * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (-t ^ 2 / (2 * s2) + E) := by rw [Real.exp_add]; ring
    _ ≤ K * p0 * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (-t ^ 2 / (2 * s2) + E) := by gcongr

lemma final_lower {K pt p0 dD dD' κ s2 t Q E1 E2 E ε : ℝ} (m : ℕ) (hK : 0 < K) (hdD : 0 < dD)
    (hdD' : 0 < dD') (hs2 : 0 < s2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hQ : Q = t ^ 2 * κ)
    (hdet : dD' = κ * dD) (hk1 : 1 ≤ (1 + ε) * (κ * s2)) (hk2 : (1 - ε) * (κ * s2) ≤ 1)
    (hpt : Real.exp (-Q / 2 - E1) / Real.sqrt ((2 * Real.pi) ^ (m + 1) * dD) ≤ pt)
    (hp0 : p0 ≤ Real.exp E2 / Real.sqrt ((2 * Real.pi) ^ m * dD'))
    (hE : ε + ε * (t ^ 2 / s2) + E1 + E2 ≤ E) :
    K * p0 * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
      Real.exp (-t ^ 2 / (2 * s2) - E) ≤ K * pt := by
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith [mul_nonpos_iff.2 (Or.inr ⟨h, hdD.le⟩)]
  have hG : 0 < Real.sqrt ((2 * Real.pi) ^ m * dD') := Real.sqrt_pos.2 (by positivity)
  have h2π : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hss : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  rw [sqrt_split m hdD hκ hdet] at hpt
  set G := Real.sqrt ((2 * Real.pi) ^ m * dD')
  -- √(κ s2) ≥ e^{-ε}
  have hks : Real.exp (-ε) ≤ Real.sqrt κ * Real.sqrt s2 := by
    rw [← Real.sqrt_mul hκ.le, Real.le_sqrt (Real.exp_pos _).le (by positivity), sq, ← Real.exp_add]
    have h1 : 1 + (ε + ε) ≤ Real.exp (ε + ε) := by linarith [Real.add_one_le_exp (ε + ε)]
    have h2 : Real.exp (-ε + -ε) * Real.exp (ε + ε) = 1 := by rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (-ε + -ε) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 h5.le]
  have hexp : E2 + (-t ^ 2 / (2 * s2) - E) ≤ -Q / 2 - E1 + -ε := by
    have : -t ^ 2 / (2 * s2) - ε * (t ^ 2 / s2) ≤ -Q / 2 := by
      rw [hQ]
      have hk3 : κ ≤ (1 + 2 * ε) / s2 := by
        rw [le_div_iff₀ hs2]; nlinarith
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have : t ^ 2 * κ ≤ t ^ 2 * ((1 + 2 * ε) / s2) := mul_le_mul_of_nonneg_left hk3 ht2
      have e : t ^ 2 * ((1 + 2 * ε) / s2) = t ^ 2 / s2 + 2 * (ε * (t ^ 2 / s2)) := by field_simp
      have e2 : -t ^ 2 / (2 * s2) = -(t ^ 2 / s2) / 2 := by field_simp
      rw [e2]; linarith
    linarith
  calc K * p0 * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ * Real.exp (-t ^ 2 / (2 * s2) - E)
      ≤ K * (Real.exp E2 / G) * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (-t ^ 2 / (2 * s2) - E) := by gcongr
    _ = K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (E2 + (-t ^ 2 / (2 * s2) - E)) := by rw [Real.exp_add]; ring
    _ ≤ K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ * Real.exp (-Q / 2 - E1 + -ε) := by
        gcongr
    _ = K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          (Real.exp (-Q / 2 - E1) * Real.exp (-ε)) := by rw [Real.exp_add]
    _ ≤ K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          (Real.exp (-Q / 2 - E1) * (Real.sqrt κ * Real.sqrt s2)) := by gcongr
    _ = K * (Real.exp (-Q / 2 - E1) / (G * Real.sqrt (2 * Real.pi) / Real.sqrt κ)) := by
        field_simp
    _ ≤ K * pt := mul_le_mul_of_nonneg_left hpt hK.le

lemma sqrt_le_kk {m kR : ℝ} (hm0 : 0 ≤ m) (hmk : m ≤ kR) (hk1 : 1 ≤ kR) :
    Real.sqrt m ≤ kR * Real.sqrt kR := by
  calc Real.sqrt m ≤ Real.sqrt kR := Real.sqrt_le_sqrt hmk
    _ = 1 * Real.sqrt kR := (one_mul _).symm
    _ ≤ kR * Real.sqrt kR := mul_le_mul_of_nonneg_right hk1 (Real.sqrt_nonneg _)

lemma reg32 {d0 S kR m τ L s Q : ℝ} (hS : 2 * d0 ≤ S) (hd0 : 0 < d0) (hm0 : 0 ≤ m) (hmk : m ≤ kR)
    (hk1 : 1 ≤ kR) (hτ0 : 0 < τ) (hL0 : 0 ≤ L) (hs : 0 < s)
    (hkey : S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) ≤ s) (hQ : Q ≤ 4 * m * L) :
    d0 * τ / s * Real.sqrt Q ≤ 1 := by
  have hsQ : Real.sqrt Q ≤ 2 * Real.sqrt m * Real.sqrt L := by
    calc Real.sqrt Q ≤ Real.sqrt (4 * m * L) := Real.sqrt_le_sqrt hQ
      _ = 2 * Real.sqrt m * Real.sqrt L := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm := sqrt_le_kk hm0 hmk hk1
  have hA : 0 ≤ τ * Real.sqrt L := by positivity
  have h1 : 2 * d0 * (Real.sqrt m * (τ * Real.sqrt L)) ≤ S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) := by
    have := mul_le_mul hS (mul_le_mul_of_nonneg_right hm hA) (by positivity) (by linarith)
    linarith [this]
  rw [div_mul_eq_mul_div, div_le_one hs]
  calc d0 * τ * Real.sqrt Q ≤ d0 * τ * (2 * Real.sqrt m * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left hsQ (by positivity)
    _ = 2 * d0 * (Real.sqrt m * (τ * Real.sqrt L)) := by ring
    _ ≤ s := by linarith

lemma eps_bound {cA d1 S kR m τ L s nh : ℝ} (hcA : 0 < cA) (hd1 : 0 < d1) (hScA : 4 * cA * d1 ≤ S)
    (hm0 : 0 ≤ m) (hmk : m ≤ kR) (hk1 : 1 ≤ kR) (hτ0 : 0 < τ) (hL0 : 0 ≤ L) (hs : 0 < s)
    (hkey : S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) ≤ s)
    (hhb : s * nh ≤ 2 * d1 * Real.sqrt m * Real.sqrt L) :
    cA * (nh * τ) ≤ 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L / s) ∧
      cA * (nh * τ) ≤ 1 / 2 := by
  have hm := sqrt_le_kk hm0 hmk hk1
  have hW0 : 0 ≤ τ * Real.sqrt L := by positivity
  have h1 : cA * (nh * τ) * s ≤ 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L) := by
    have a1 : cA * τ * (s * nh) ≤ cA * τ * (2 * d1 * Real.sqrt m * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hhb (by positivity)
    have a2 : Real.sqrt m * (τ * Real.sqrt L) ≤ kR * Real.sqrt kR * (τ * Real.sqrt L) :=
      mul_le_mul_of_nonneg_right hm hW0
    have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 2 * cA * d1)
    nlinarith
  have hA : cA * (nh * τ) ≤ 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L / s) := by
    rw [mul_div_assoc', le_div_iff₀ hs]; exact h1
  refine ⟨hA, hA.trans ?_⟩
  have hW : kR * Real.sqrt kR * τ * Real.sqrt L / s * S ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hs]; nlinarith
  have hS0 : 0 < S := by nlinarith
  have hW' : kR * Real.sqrt kR * τ * Real.sqrt L / s ≤ 1 / S := by
    rw [le_div_iff₀ hS0]; exact hW
  calc 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L / s) ≤ 2 * cA * d1 * (1 / S) :=
        mul_le_mul_of_nonneg_left hW' (by positivity)
    _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hS0]; linarith

lemma cmp {qC qCb qD qDt b2 ε : ℝ} (hD : qD = qC + b2) (hDt : qDt = qCb + b2)
    (h : |qCb - qC| ≤ ε * qC) (hqC : 0 ≤ qC) (hb2 : 0 ≤ b2) (hε : 0 ≤ ε) :
    (1 - ε) * qD ≤ qDt ∧ qDt ≤ (1 + ε) * qD := by
  have := abs_le.1 h
  constructor <;> nlinarith [mul_nonneg hε hb2]

lemma n_params {c8 c9 S kR τ L β2 : ℝ} (hc8 : 0 < c8) (hc9 : 0 < c9) (hk1 : 1 ≤ kR) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ min (c8 / 2) (Real.exp (-1) / 2) / kR) (hLeq : L = -Real.log τ) (hL1 : 1 ≤ L)
    (hSc9 : 4 * c9 ≤ S ^ 2) (hβ : S ^ 2 * kR ^ 3 * τ ^ 2 * L ≤ β2) :
    2 * τ ≤ c8 / kR ∧ 2 * τ ≤ Real.exp (-1) ∧
      c9 * kR ^ 3 * (2 * τ) ^ 2 * |Real.log (2 * τ)| ≤ β2 := by
  have hk0 : 0 < kR := by linarith
  have h1 : τ ≤ c8 / 2 / kR := hτ1.trans (div_le_div_of_nonneg_right (min_le_left _ _) hk0.le)
  have h2 : τ ≤ Real.exp (-1) / 2 / kR := hτ1.trans (div_le_div_of_nonneg_right (min_le_right _ _) hk0.le)
  have h2' : τ ≤ Real.exp (-1) / 2 := h2.trans (div_le_self (by positivity) hk1)
  refine ⟨?_, by linarith, ?_⟩
  · rw [le_div_iff₀ hk0]; rw [le_div_iff₀ hk0] at h1; linarith
  · have hlt : 2 * τ < 1 := by
      have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rw [Real.exp_zero] at this; linarith
    have hlog : |Real.log (2 * τ)| ≤ L := by
      rw [abs_of_neg (Real.log_neg (by positivity) hlt), Real.log_mul (by norm_num) hτ0.ne', hLeq]
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
    have hk3 : 0 ≤ kR ^ 3 := by positivity
    calc c9 * kR ^ 3 * (2 * τ) ^ 2 * |Real.log (2 * τ)| ≤ c9 * kR ^ 3 * (2 * τ) ^ 2 * L :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * c9 * (kR ^ 3 * τ ^ 2 * L) := by ring
      _ ≤ S ^ 2 * (kR ^ 3 * τ ^ 2 * L) := mul_le_mul_of_nonneg_right hSc9 (by positivity)
      _ ≤ β2 := by linarith

lemma region51 {c11 S kR τ L s Q : ℝ} (hSc11 : 16 ≤ c11 * S) (hc11 : 0 < c11) (hk1 : 1 ≤ kR)
    (hτ0 : 0 < τ) (hL1 : 1 ≤ L) (hs : 0 < s)
    (hkey : S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) ≤ Real.sqrt s) (hQ : Q ≤ 32 * L) :
    2 * τ / Real.sqrt (s / 2) * Real.sqrt Q ≤ c11 / kR := by
  have hk0 : 0 < kR := by linarith
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hS0 : 0 < S := by
    by_contra h; rw [not_lt] at h; nlinarith
  have hsQ : Real.sqrt Q ≤ 4 * Real.sqrt 2 * Real.sqrt L := by
    calc Real.sqrt Q ≤ Real.sqrt (32 * L) := Real.sqrt_le_sqrt hQ
      _ = 4 * Real.sqrt 2 * Real.sqrt L := by
        rw [Real.sqrt_mul (by norm_num), show (32 : ℝ) = 4 ^ 2 * 2 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (s / 2) = Real.sqrt s / Real.sqrt 2 := Real.sqrt_div' s (by norm_num)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hkk : kR ≤ kR * Real.sqrt kR := by
    have : 1 ≤ Real.sqrt kR := by rw [Real.one_le_sqrt]; exact hk1
    nlinarith
  have hW : S * kR * (τ * Real.sqrt L) ≤ Real.sqrt s := by
    have : S * kR * (τ * Real.sqrt L) ≤ S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) := by
      have := mul_le_mul_of_nonneg_left hkk hS0.le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  rw [hs2, le_div_iff₀ hk0]
  have e : 2 * τ / (Real.sqrt s / Real.sqrt 2) * Real.sqrt Q * kR =
      2 * Real.sqrt 2 * (τ * kR * Real.sqrt Q) / Real.sqrt s := by field_simp
  rw [e, div_le_iff₀ hss]
  have h1 : τ * kR * Real.sqrt Q ≤ τ * kR * (4 * Real.sqrt 2 * Real.sqrt L) :=
    mul_le_mul_of_nonneg_left hsQ (by positivity)
  have h2 : 2 * Real.sqrt 2 * (τ * kR * (4 * Real.sqrt 2 * Real.sqrt L)) = 16 * (kR * (τ * Real.sqrt L)) := by
    nlinarith [h22]
  have h3 : 16 * (kR * (τ * Real.sqrt L)) ≤ c11 * (S * kR * (τ * Real.sqrt L)) := by
    have := mul_le_mul_of_nonneg_right hSc11 (by positivity : (0 : ℝ) ≤ kR * (τ * Real.sqrt L))
    nlinarith
  have h4 : c11 * (S * kR * (τ * Real.sqrt L)) ≤ c11 * Real.sqrt s := mul_le_mul_of_nonneg_left hW hc11.le
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
  linarith

lemma lin_final {ε u W c12 c13 cA d1 τ T1 T2 T3 : ℝ} (hε : ε ≤ 2 * cA * d1 * W)
    (hεu : ε * u ≤ 2 * cA * d1 * W * u) (hT1 : T1 ≤ 3 * c13 * W) (hT2 : T2 ≤ 32 * c13 * W * u)
    (hT3 : T3 ≤ 3 * c13 * W) (hcw : 0 ≤ c13 * W * u) (hcw2 : 0 ≤ c13 * W) :
    ε + ε * u + (c12 * (2 * τ) + (T1 + T2)) + (c12 * (2 * τ) + T3) ≤
      4 * c12 * τ + (2 * cA * d1 + 38 * c13) * W * (1 + u) := by
  linarith

lemma errsum {cA d1 c12 c13 kR m τ L s t Q ε : ℝ} (hcA : 0 < cA) (hd1 : 0 < d1) (hc12 : 0 < c12)
    (hc13 : 0 < c13) (hk1 : 1 ≤ kR) (hm0 : 0 ≤ m) (hmk : m ≤ kR) (hτ0 : 0 < τ) (hL1 : 1 ≤ L)
    (hs : 0 < s) (hε : ε ≤ 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s))
    (hε0 : 0 ≤ ε) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 * (t ^ 2 / s)) (hQL : Q ≤ 32 * L) :
    ε + ε * (t ^ 2 / s) +
      (c12 * (2 * τ) + c13 * (2 * τ) / Real.sqrt (s / 2) * (kR * Real.sqrt kR + Q * Real.sqrt Q)) +
      (c12 * (2 * τ) + c13 * (2 * τ) / Real.sqrt (s / 2) * (m * Real.sqrt m)) ≤
      4 * c12 * τ + (2 * cA * d1 + 38 * c13) * kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s *
        (1 + t ^ 2 / s) := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hs2 : Real.sqrt (s / 2) = Real.sqrt s / Real.sqrt 2 := Real.sqrt_div' s (by norm_num)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have hsL : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  have hkk : 1 ≤ kR * Real.sqrt kR := by
    have : 1 ≤ Real.sqrt kR := by rw [Real.one_le_sqrt]; exact hk1
    nlinarith
  have eR : (2 * cA * d1 + 38 * c13) * kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s *
      (1 + t ^ 2 / s) = (2 * cA * d1 + 38 * c13) *
        (kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s) * (1 + t ^ 2 / s) := by ring
  rw [eR]
  obtain ⟨W, hW⟩ : ∃ W, kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s = W := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, t ^ 2 / s = u := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * Real.sqrt 2 * c13 * τ / Real.sqrt s = P := ⟨_, rfl⟩
  have hinv : c13 * (2 * τ) / Real.sqrt (s / 2) = P := by
    rw [hs2, ← hP]; field_simp
  rw [hW] at hε ⊢
  rw [hu] at hQ ⊢
  rw [hinv, mul_add]
  have hW0 : 0 ≤ W := by rw [← hW]; positivity
  have hu0 : 0 ≤ u := by rw [← hu]; positivity
  have hP0 : 0 ≤ P := by rw [← hP]; positivity
  -- P * X ≤ 3 c13 W whenever X ≤ k√k
  have hPW : P * (kR * Real.sqrt kR) ≤ 3 * c13 * W := by
    rw [← hP, ← hW]
    have e : 2 * Real.sqrt 2 * c13 * τ / Real.sqrt s * (kR * Real.sqrt kR) =
        (2 * Real.sqrt 2) * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) := by ring
    have e2 : 3 * c13 * (kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s) =
        3 * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) * Real.sqrt L := by ring
    rw [e, e2]
    have hX : 0 ≤ c13 * (kR * Real.sqrt kR * τ / Real.sqrt s) := by positivity
    have a1 : (2 * Real.sqrt 2) * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) ≤
        3 * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    have a2 : 3 * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) * 1 ≤
        3 * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) * Real.sqrt L :=
      mul_le_mul_of_nonneg_left hsL (by positivity)
    linarith
  have hT3 : P * (m * Real.sqrt m) ≤ 3 * c13 * W := by
    have hmm : m * Real.sqrt m ≤ kR * Real.sqrt kR :=
      mul_le_mul hmk (Real.sqrt_le_sqrt hmk) (Real.sqrt_nonneg _) (by linarith)
    exact (mul_le_mul_of_nonneg_left hmm hP0).trans hPW
  have hT2 : P * (Q * Real.sqrt Q) ≤ 32 * c13 * W * u := by
    have hsQ : Real.sqrt Q ≤ 4 * Real.sqrt 2 * Real.sqrt L := by
      calc Real.sqrt Q ≤ Real.sqrt (32 * L) := Real.sqrt_le_sqrt hQL
        _ = 4 * Real.sqrt 2 * Real.sqrt L := by
          rw [Real.sqrt_mul (by norm_num), show (32 : ℝ) = 4 ^ 2 * 2 by norm_num,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hQQ : Q * Real.sqrt Q ≤ (2 * u) * (4 * Real.sqrt 2 * Real.sqrt L) :=
      mul_le_mul hQ hsQ (Real.sqrt_nonneg _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hQQ hP0
    have e : P * ((2 * u) * (4 * Real.sqrt 2 * Real.sqrt L)) =
        16 * c13 * (Real.sqrt 2 * Real.sqrt 2) * (τ * Real.sqrt L / Real.sqrt s) * u := by
      rw [← hP]; ring
    rw [e, h22] at h1
    have hW' : τ * Real.sqrt L / Real.sqrt s ≤ W := by
      rw [← hW]
      have : τ * Real.sqrt L / Real.sqrt s * 1 ≤ τ * Real.sqrt L / Real.sqrt s * (kR * Real.sqrt kR) :=
        mul_le_mul_of_nonneg_left hkk (by positivity)
      calc τ * Real.sqrt L / Real.sqrt s = τ * Real.sqrt L / Real.sqrt s * 1 := (mul_one _).symm
        _ ≤ _ := this
        _ = _ := by ring
    have h2 : 16 * c13 * 2 * (τ * Real.sqrt L / Real.sqrt s) * u ≤ 16 * c13 * 2 * W * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW' (by positivity)) hu0
    linarith
  exact lin_final hε (mul_le_mul_of_nonneg_right hε hu0) hPW hT2 hT3 (by positivity) (by positivity)

lemma sqrt4 {Q m L : ℝ} (hQ : Q ≤ 4 * m * L) (hm : 0 ≤ m) (hL : 0 ≤ L) :
    Real.sqrt Q ≤ 2 * Real.sqrt m * Real.sqrt L := by
  calc Real.sqrt Q ≤ Real.sqrt (4 * m * L) := Real.sqrt_le_sqrt hQ
    _ = 2 * Real.sqrt m * Real.sqrt L := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma ak_lem {cA d1 kR m τ L s2 nh μl sv se n : ℝ} (hcA : 0 < cA) (hd1 : 0 < d1) (hmk : m ≤ kR)
    (hm0 : 0 ≤ m) (hτ0 : 0 < τ) (hL0 : 0 ≤ L) (hs2 : 0 < s2) (hn : 0 < n) (hnh : 0 ≤ nh)
    (hsv0 : 0 ≤ sv) (hse0 : 0 ≤ se)
    (hμ : |μl| ≤ cA * (nh * τ) * sv * se) (hse : se ≤ Real.sqrt s2)
    (hsv : sv ≤ (Real.sqrt n)⁻¹ * (2 * d1 * Real.sqrt m * Real.sqrt L))
    (hhb : Real.sqrt s2 * nh ≤ 2 * d1 * Real.sqrt m * Real.sqrt L) :
    |Real.sqrt n * μl| ≤ 4 * cA * d1 ^ 2 * kR * τ * L := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  rw [abs_mul, abs_of_pos hsn]
  set B := 2 * d1 * Real.sqrt m * Real.sqrt L with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : cA * (nh * τ) * sv * se ≤ cA * τ * (nh * Real.sqrt s2) * ((Real.sqrt n)⁻¹ * B) := by
    have a1 : sv * se ≤ ((Real.sqrt n)⁻¹ * B) * Real.sqrt s2 :=
      mul_le_mul hsv hse hse0 (by positivity)
    have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ cA * (nh * τ))
    nlinarith
  have h2 : cA * τ * (nh * Real.sqrt s2) * ((Real.sqrt n)⁻¹ * B) ≤ cA * τ * B * ((Real.sqrt n)⁻¹ * B) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hhb : nh * Real.sqrt s2 ≤ B)
      (by positivity : (0:ℝ) ≤ cA * τ)) (by positivity : (0:ℝ) ≤ (Real.sqrt n)⁻¹ * B)
    linarith
  have hBB : B * B = 4 * d1 ^ 2 * m * L := by
    rw [hB]
    have h1 := Real.mul_self_sqrt hm0
    have h2 := Real.mul_self_sqrt hL0
    calc 2 * d1 * Real.sqrt m * Real.sqrt L * (2 * d1 * Real.sqrt m * Real.sqrt L) =
        4 * d1 ^ 2 * (Real.sqrt m * Real.sqrt m) * (Real.sqrt L * Real.sqrt L) := by ring
      _ = _ := by rw [h1, h2]
  have h3 : Real.sqrt n * (cA * τ * B * ((Real.sqrt n)⁻¹ * B)) = 4 * cA * d1 ^ 2 * m * τ * L := by
    rw [show Real.sqrt n * (cA * τ * B * ((Real.sqrt n)⁻¹ * B)) =
      cA * τ * (B * B) * (Real.sqrt n * (Real.sqrt n)⁻¹) by ring, mul_inv_cancel₀ hsn.ne', hBB]
    ring
  have h4 : 4 * cA * d1 ^ 2 * m * τ * L ≤ 4 * cA * d1 ^ 2 * kR * τ * L := by
    have : 0 ≤ 4 * cA * d1 ^ 2 * τ * L := by positivity
    nlinarith
  calc Real.sqrt n * |μl| ≤ Real.sqrt n * (cA * τ * B * ((Real.sqrt n)⁻¹ * B)) :=
        mul_le_mul_of_nonneg_left (hμ.trans (h1.trans h2)) hsn.le
    _ ≤ _ := by rw [h3]; exact h4

end Z61


-- ===== Z51A =====

open UniformKIV
open scoped Matrix

namespace Z51

lemma isHerm_of_symm {k : ℕ} {B : Matrix (Fin k) (Fin k) ℝ} (hB : B.IsSymm) : B.IsHermitian := by
  show Bᴴ = B
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB

lemma dot_mulVec_transpose {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) (v y : Fin k → ℝ) :
    v ⬝ᵥ (Wᵀ *ᵥ y) = (W *ᵥ v) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma rdot {k : ℕ} (x y : EuclideanSpace ℝ (Fin k)) :
    inner ℝ x y = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Determinant comparison under a two-sided Loewner bound. -/
lemma det_cmp {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {s lo hi : ℝ} (hs : 0 < s) (hBpd : ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm B u u)
    (hlo : 0 ≤ lo) (hl : ∀ u, lo * quadForm B u u ≤ quadForm A u u)
    (hh : ∀ u, quadForm A u u ≤ hi * quadForm B u u) :
    lo ^ k * B.det ≤ A.det ∧ A.det ≤ hi ^ k * B.det := by
  have hBH := isHerm_of_symm hB
  obtain ⟨lam, hlam⟩ : ∃ lam, hBH.eigenvalues = lam := ⟨_, rfl⟩
  obtain ⟨ub, hub⟩ : ∃ ub, hBH.eigenvectorBasis = ub := ⟨_, rfl⟩
  have hv : ∀ j, B *ᵥ WithLp.ofLp (ub j) = lam j • WithLp.ofLp (ub j) := by
    intro j; have := hBH.mulVec_eigenvectorBasis j; rw [hlam, hub] at this; exact this
  have horth : ∀ i j, WithLp.ofLp (ub i) ⬝ᵥ WithLp.ofLp (ub j) = if i = j then 1 else 0 := by
    intro i j; rw [← rdot]; exact orthonormal_iff_ite.1 ub.orthonormal i j
  -- eigenvalues of B are positive
  have hlampos : ∀ j, 0 < lam j := by
    intro j
    have h1 := hBpd (ub j)
    have hn : ‖ub j‖ = 1 := ub.orthonormal.1 j
    have h2 : quadForm B (ub j) (ub j) = lam j := by
      unfold quadForm; rw [hv, dotProduct_smul, smul_eq_mul, horth, if_pos rfl, mul_one]
    rw [hn, one_pow, mul_one, h2] at h1
    exact lt_of_lt_of_le hs h1
  let U : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun r j => WithLp.ofLp (ub j) r
  have hUU : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [← horth i j]; rfl
  have hBU : B * U = U * Matrix.diagonal lam := by
    ext r j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    have := congrFun (hv j) r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    show ∑ x, B r x * WithLp.ofLp (ub j) x = WithLp.ofLp (ub j) r * lam j
    rw [this]; ring
  let c : Fin k → ℝ := fun j => (Real.sqrt (lam j))⁻¹
  let W : Matrix (Fin k) (Fin k) ℝ := U * Matrix.diagonal c
  have hWBW : Wᵀ * B * W = 1 := by
    have e : Wᵀ * B * W = Matrix.diagonal c * (Uᵀ * U) * Matrix.diagonal lam * Matrix.diagonal c := by
      calc Wᵀ * B * W = Matrix.diagonal c * (Uᵀ * (B * U)) * Matrix.diagonal c := by
            simp only [W, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
        _ = _ := by rw [hBU]; simp only [Matrix.mul_assoc]
    rw [e, hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1; funext j
    simp only [c]
    have h1 := Real.mul_self_sqrt (hlampos j).le
    have h2 : Real.sqrt (lam j) ≠ 0 := (Real.sqrt_pos.2 (hlampos j)).ne'
    field_simp
    linarith
  have hdetB : B.det * W.det ^ 2 = 1 := by
    have := congrArg Matrix.det hWBW
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    linear_combination this
  let C : Matrix (Fin k) (Fin k) ℝ := Wᵀ * A * W
  have hdetC : C.det = A.det * W.det ^ 2 := by
    simp only [C, Matrix.det_mul, Matrix.det_transpose]; ring
  have hCs : C.IsSymm := by
    simp only [C, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hA.eq,
      Matrix.mul_assoc]
  have hCH := isHerm_of_symm hCs
  -- eigenvalues of C lie in [lo, hi]
  have hqW : ∀ (M : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ),
      v ⬝ᵥ ((Wᵀ * M * W) *ᵥ v) = quadForm M (WithLp.toLp 2 (W *ᵥ v)) (WithLp.toLp 2 (W *ᵥ v)) := by
    intro M v
    unfold quadForm
    rw [WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_mulVec_transpose]
  have hμ : ∀ i, lo ≤ hCH.eigenvalues i ∧ hCH.eigenvalues i ≤ hi := by
    intro i
    have he := hCH.eigenvalues_eq i
    simp only [star_trivial, RCLike.re_to_real] at he
    obtain ⟨v, hv'⟩ : ∃ v, (⇑(hCH.eigenvectorBasis i) : Fin k → ℝ) = v := ⟨_, rfl⟩
    have hvv : v ⬝ᵥ v = 1 := by
      rw [← hv', ← rdot]
      have := hCH.eigenvectorBasis.orthonormal.1 i
      rw [real_inner_self_eq_norm_sq, this, one_pow]
    rw [hv'] at he
    have hB1 : quadForm B (WithLp.toLp 2 (W *ᵥ v)) (WithLp.toLp 2 (W *ᵥ v)) = 1 := by
      rw [← hqW, hWBW, Matrix.one_mulVec, hvv]
    have hAq : hCH.eigenvalues i = quadForm A (WithLp.toLp 2 (W *ᵥ v)) (WithLp.toLp 2 (W *ᵥ v)) := by
      rw [he, ← hqW]
    have h1 := hl (WithLp.toLp 2 (W *ᵥ v))
    have h2 := hh (WithLp.toLp 2 (W *ᵥ v))
    rw [hB1, mul_one] at h1 h2
    rw [hAq]; exact ⟨h1, h2⟩
  have hprod : C.det = ∏ i, hCH.eigenvalues i := by
    rw [hCH.det_eq_prod_eigenvalues]; simp
  have hlo' : lo ^ k ≤ C.det := by
    rw [hprod]
    have := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hlo) (fun i _ => (hμ i).1)
    simpa using this
  have hhi' : C.det ≤ hi ^ k := by
    rw [hprod]
    have := Finset.prod_le_prod (s := Finset.univ) (fun i _ => le_trans hlo (hμ i).1)
      (fun i _ => (hμ i).2)
    simpa using this
  have hAC : A.det = C.det * B.det := by
    rw [hdetC]; linear_combination (-A.det) * hdetB
  have hBpos : 0 < B.det := by
    rcases lt_trichotomy B.det 0 with h | h | h
    · nlinarith [sq_nonneg W.det]
    · rw [h, zero_mul] at hdetB; exact absurd hdetB zero_ne_one
    · exact h
  rw [hAC]
  exact ⟨mul_le_mul_of_nonneg_right hlo' hBpos.le, mul_le_mul_of_nonneg_right hhi' hBpos.le⟩

end Z51


-- ===== Z51C =====

namespace Z51

lemma one_sub_ge_exp {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : Real.exp (-(2 * y)) ≤ 1 - y := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * y)
  have h2 : 1 ≤ Real.exp (2 * y) * (1 - y) := by
    have h3 : (1 + 2 * y + (2 * y) ^ 2 / 2) * (1 - y) ≤ Real.exp (2 * y) * (1 - y) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith [sq_nonneg y]
  have h4 : Real.exp (-(2 * y)) * Real.exp (2 * y) = 1 := by rw [← Real.exp_add]; simp
  have h5 := Real.exp_pos (-(2 * y))
  nlinarith

lemma sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  rw [show Real.exp x = Real.exp (x / 2) ^ 2 by rw [← Real.exp_nat_mul]; ring_nf,
    Real.sqrt_sq (Real.exp_pos _).le]

lemma k_sqrtQ {k Q : ℝ} (hk : 0 ≤ k) (hQ : 0 ≤ Q) : k * Real.sqrt Q ≤ k * Real.sqrt k + Q * Real.sqrt Q := by
  rcases le_total Q k with h | h
  · have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hk
    have : 0 ≤ Q * Real.sqrt Q := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg Q)
    have : 0 ≤ k * Real.sqrt k := by positivity
    linarith

/-- Upper combination. -/
lemma up51 {k : ℕ} {G pt y ε dD dDt Q E1 E : ℝ} (hdD : 0 < dD) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hy0 : 0 ≤ y) (hpt : pt ≤ (1 + y) / Real.sqrt ((2 * Real.pi) ^ k * dDt))
    (hdet : (1 - ε) ^ k * dD ≤ dDt) (hG : G ≤ -Q / 2 + E1) (hE : E1 + y + k * ε ≤ E) :
    Real.exp G * pt ≤ Real.exp (-Q / 2 + E) / Real.sqrt ((2 * Real.pi) ^ k * dD) := by
  have hπ : 0 < (2 * Real.pi) ^ k := by positivity
  have hS : 0 < Real.sqrt ((2 * Real.pi) ^ k * dD) := Real.sqrt_pos.2 (by positivity)
  -- (1-ε)^k ≥ exp(-2kε)
  have h1 : Real.exp (-(2 * ε)) ≤ 1 - ε := one_sub_ge_exp hε0 hε
  have h2 : Real.exp (-(2 * ε)) ^ k ≤ (1 - ε) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le h1 k
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp (k * -(2 * ε)) * ((2 * Real.pi) ^ k * dD) ≤ (2 * Real.pi) ^ k * dDt := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (2 * Real.pi) ^ k * dD)
    nlinarith
  have h4 : Real.exp (-(k * ε)) * Real.sqrt ((2 * Real.pi) ^ k * dD) ≤
      Real.sqrt ((2 * Real.pi) ^ k * dDt) := by
    have := Real.sqrt_le_sqrt h3
    rwa [Real.sqrt_mul (Real.exp_pos _).le, sqrt_exp,
      show k * -(2 * ε) / 2 = -(k * ε) by ring] at this
  have hS' : 0 < Real.sqrt ((2 * Real.pi) ^ k * dDt) := lt_of_lt_of_le (by positivity) h4
  have h5 : pt ≤ (1 + y) * Real.exp (k * ε) / Real.sqrt ((2 * Real.pi) ^ k * dD) := by
    refine le_trans hpt ?_
    rw [div_le_div_iff₀ hS' hS]
    have e : Real.exp (k * ε) * Real.exp (-(k * ε)) = 1 := by rw [← Real.exp_add]; simp
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (1 + y) * Real.exp (k * ε))
    calc (1 + y) * Real.sqrt ((2 * Real.pi) ^ k * dD) =
        (1 + y) * Real.exp (k * ε) * (Real.exp (-(k * ε)) * Real.sqrt ((2 * Real.pi) ^ k * dD)) := by
          rw [show (1 + y) * Real.exp (k * ε) * (Real.exp (-(k * ε)) *
            Real.sqrt ((2 * Real.pi) ^ k * dD)) = (1 + y) * (Real.exp (k * ε) * Real.exp (-(k * ε))) *
            Real.sqrt ((2 * Real.pi) ^ k * dD) by ring, e, mul_one]
      _ ≤ _ := this
  have h6 : 1 + y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have h7 : Real.exp G * ((1 + y) * Real.exp (k * ε)) ≤ Real.exp (-Q / 2 + E) := by
    have : Real.exp G * (Real.exp y * Real.exp (k * ε)) ≤ Real.exp (-Q / 2 + E) := by
      rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
    refine le_trans ?_ this
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
  calc Real.exp G * pt ≤ Real.exp G * ((1 + y) * Real.exp (k * ε) / Real.sqrt ((2 * Real.pi) ^ k * dD)) :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
    _ = Real.exp G * ((1 + y) * Real.exp (k * ε)) / Real.sqrt ((2 * Real.pi) ^ k * dD) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right h7 hS.le

/-- Lower combination. -/
lemma lo51 {k : ℕ} {G pt y ε dD dDt Q E1 E : ℝ} (hdD : 0 < dD) (hdDt : 0 < dDt) (hε0 : 0 ≤ ε)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (hpt : (1 - y) / Real.sqrt ((2 * Real.pi) ^ k * dDt) ≤ pt)
    (hdet : dDt ≤ (1 + ε) ^ k * dD) (hG : -Q / 2 - E1 ≤ G) (hE : E1 + 2 * y + k * ε ≤ E) :
    Real.exp (-Q / 2 - E) / Real.sqrt ((2 * Real.pi) ^ k * dD) ≤ Real.exp G * pt := by
  have hπ : 0 < (2 * Real.pi) ^ k := by positivity
  have hS : 0 < Real.sqrt ((2 * Real.pi) ^ k * dD) := Real.sqrt_pos.2 (by positivity)
  have hS' : 0 < Real.sqrt ((2 * Real.pi) ^ k * dDt) := Real.sqrt_pos.2 (by positivity)
  have h1 : 1 + ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  have h2 : (1 + ε) ^ k ≤ Real.exp ε ^ k := pow_le_pow_left₀ (by linarith) h1 k
  rw [← Real.exp_nat_mul] at h2
  have h3 : (2 * Real.pi) ^ k * dDt ≤ Real.exp (k * ε) * ((2 * Real.pi) ^ k * dD) := by
    have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (2 * Real.pi) ^ k * dD)
    nlinarith
  have h4 : Real.sqrt ((2 * Real.pi) ^ k * dDt) ≤
      Real.exp (k * ε) * Real.sqrt ((2 * Real.pi) ^ k * dD) := by
    have := Real.sqrt_le_sqrt h3
    rw [Real.sqrt_mul (Real.exp_pos _).le, sqrt_exp] at this
    refine le_trans this (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    apply Real.exp_le_exp.2
    have : 0 ≤ (k : ℝ) * ε := by positivity
    linarith
  have h5 : Real.exp (-(2 * y)) ≤ 1 - y := one_sub_ge_exp hy0 hy
  have h6 : Real.exp (-(2 * y)) * Real.exp (-(k * ε)) / Real.sqrt ((2 * Real.pi) ^ k * dD) ≤ pt := by
    refine le_trans ?_ hpt
    rw [div_le_div_iff₀ hS hS']
    have e : Real.exp (-(k * ε)) * Real.exp (k * ε) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-(2 * y)) * Real.exp (-(k * ε)) * Real.sqrt ((2 * Real.pi) ^ k * dDt) ≤
        Real.exp (-(2 * y)) * Real.exp (-(k * ε)) * (Real.exp (k * ε) * Real.sqrt ((2 * Real.pi) ^ k * dD)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = Real.exp (-(2 * y)) * Real.sqrt ((2 * Real.pi) ^ k * dD) := by
          rw [show Real.exp (-(2 * y)) * Real.exp (-(k * ε)) * (Real.exp (k * ε) *
            Real.sqrt ((2 * Real.pi) ^ k * dD)) = Real.exp (-(2 * y)) * (Real.exp (-(k * ε)) *
            Real.exp (k * ε)) * Real.sqrt ((2 * Real.pi) ^ k * dD) by ring, e, mul_one]
      _ ≤ (1 - y) * Real.sqrt ((2 * Real.pi) ^ k * dD) :=
          mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
  have h7 : Real.exp (-Q / 2 - E) ≤ Real.exp G * (Real.exp (-(2 * y)) * Real.exp (-(k * ε))) := by
    rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  calc Real.exp (-Q / 2 - E) / Real.sqrt ((2 * Real.pi) ^ k * dD) ≤
      Real.exp G * (Real.exp (-(2 * y)) * Real.exp (-(k * ε))) / Real.sqrt ((2 * Real.pi) ^ k * dD) :=
        div_le_div_of_nonneg_right h7 hS.le
    _ = Real.exp G * (Real.exp (-(2 * y)) * Real.exp (-(k * ε)) / Real.sqrt ((2 * Real.pi) ^ k * dD)) := by
        ring
    _ ≤ Real.exp G * pt := mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le

end Z51


-- ===== Z51D =====

open MeasureTheory ProbabilityTheory UniformKIV

namespace Z51

lemma log2tau {τ : ℝ} (hτ0 : 0 < τ) (hτ : 2 * τ ≤ 1) : |Real.log (2 * τ)| ≤ |Real.log τ| := by
  have h1 : Real.log (2 * τ) ≤ 0 := Real.log_nonpos (by linarith) hτ
  have h2 : Real.log τ < 0 := Real.log_neg hτ0 (by linarith)
  have h3 : Real.log (2 * τ) = Real.log 2 + Real.log τ := Real.log_mul (by norm_num) hτ0.ne'
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [abs_of_nonpos h1, abs_of_neg h2]; linarith

lemma ybound {c7 c9 k τ σs L β : ℝ} (hc7 : 0 < c7) (hc9 : 256 * c7 ^ 2 ≤ c9) (hk : 1 ≤ k)
    (hτ0 : 0 < τ) (hL : 1 ≤ L) (hβ : c9 * k ^ 3 * τ ^ 2 * L ≤ β ^ 2) (hβσ : |β| ≤ σs)
    (hτc : 8 * c7 * τ ≤ 1) :
    c7 * (k * Real.sqrt k * (2 * τ) / (σs / 2) + 2 * τ) ≤ 1 / 2 := by
  have hk0 : 0 < k := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hc9p : 0 < c9 := lt_of_lt_of_le (by positivity) hc9
  -- σs ≥ 16 c7 k √k τ
  have h1 : (16 * c7 * (k * Real.sqrt k * τ)) ^ 2 ≤ β ^ 2 := by
    have e : (16 * c7 * (k * Real.sqrt k * τ)) ^ 2 = 256 * c7 ^ 2 * k ^ 3 * τ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hk0.le]; ring
    rw [e]
    have h2 : 256 * c7 ^ 2 * k ^ 3 * τ ^ 2 ≤ c9 * k ^ 3 * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc9 (by positivity)) (by positivity)
    have h3 : c9 * k ^ 3 * τ ^ 2 ≤ c9 * k ^ 3 * τ ^ 2 * L := le_mul_of_one_le_right (by positivity) hL
    linarith
  have h2 : 16 * c7 * (k * Real.sqrt k * τ) ≤ σs := by
    have := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs] at this
    linarith
  have hσs : 0 < σs := lt_of_lt_of_le (by positivity) h2
  have h3 : k * Real.sqrt k * (2 * τ) / (σs / 2) = 4 * (k * Real.sqrt k * τ) / σs := by
    field_simp; ring
  rw [h3]
  have h4 : c7 * (4 * (k * Real.sqrt k * τ) / σs) ≤ 1 / 4 := by
    rw [← mul_div_assoc, div_le_iff₀ hσs]; linarith
  have h5 : c7 * (4 * (k * Real.sqrt k * τ) / σs + 2 * τ) =
      c7 * (4 * (k * Real.sqrt k * τ) / σs) + 2 * c7 * τ := by ring
  rw [h5]; linarith

lemma errb {e3 cA e1 c7 τ σs σ0 k Q sk sQ y ε T : ℝ} (he3 : 0 ≤ e3) (hcA : 0 ≤ cA) (he1 : 0 ≤ e1)
    (hc7 : 0 ≤ c7) (hτ0 : 0 ≤ τ) (hσ0 : 0 < σ0) (hσ : σ0 ≤ σs) (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    (hsk : 0 ≤ sk) (hsQ : 0 ≤ sQ) (hT : T = k * sk + Q * sQ) (hksQ : k * sQ ≤ T)
    (hy : y = c7 * (k * sk * (2 * τ) / (σs / 2) + 2 * τ))
    (hε : ε ≤ cA * e1 * τ * sQ / σs) :
    e3 * τ / σs * (Q * sQ) + 2 * y + k * ε ≤ 4 * c7 * τ + (e3 + cA * e1 + 8 * c7) * τ / σ0 * T ∧
    e3 * τ / σs * (Q * sQ) + y + k * ε ≤ 4 * c7 * τ + (e3 + cA * e1 + 8 * c7) * τ / σ0 * T := by
  have hσs : 0 < σs := lt_of_lt_of_le hσ0 hσ
  obtain ⟨W, hW⟩ : ∃ W, τ / σs = W := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [← hW]; positivity
  have hW1 : W ≤ τ / σ0 := by rw [← hW]; exact div_le_div_of_nonneg_left hτ0 hσ0 hσ
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hks : 0 ≤ k * sk := by positivity
  have hQs : 0 ≤ Q * sQ := by positivity
  have hQT : Q * sQ ≤ T := by rw [hT]; linarith
  have hkT : k * sk ≤ T := by rw [hT]; linarith
  have e1' : e3 * τ / σs * (Q * sQ) = e3 * W * (Q * sQ) := by rw [← hW]; ring
  have e2' : y = 4 * c7 * W * (k * sk) + 2 * c7 * τ := by
    rw [hy, ← hW]; field_simp; ring
  have e3' : cA * e1 * τ * sQ / σs = cA * e1 * W * sQ := by rw [← hW]; ring
  rw [e3'] at hε
  have h1 : e3 * W * (Q * sQ) ≤ e3 * W * T := mul_le_mul_of_nonneg_left hQT (by positivity)
  have h2 : 4 * c7 * W * (k * sk) ≤ 4 * c7 * W * T := mul_le_mul_of_nonneg_left hkT (by positivity)
  have h3 : k * ε ≤ cA * e1 * W * T := by
    calc k * ε ≤ k * (cA * e1 * W * sQ) := mul_le_mul_of_nonneg_left hε hk
      _ = cA * e1 * W * (k * sQ) := by ring
      _ ≤ cA * e1 * W * T := mul_le_mul_of_nonneg_left hksQ (by positivity)
  have h4 : (e3 + cA * e1 + 8 * c7) * W * T ≤ (e3 + cA * e1 + 8 * c7) * τ / σ0 * T := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW1 (by positivity)) hT0
  have h5 : 0 ≤ 4 * c7 * W * T := by positivity
  rw [e1', e2']
  constructor <;> nlinarith

end Z51

set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ c8 c9 c11 c12 c13 : ℝ, 0 < c8 ∧ 0 < c9 ∧ 0 < c11 ∧ 0 < c12 ∧ 0 < c13 ∧
      ∀ (k : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (a : ℝ),
      1 ≤ k → 0 < a → (∀ᵐ y ∂ν, ‖y‖ ≤ a) → ∫ y, y ∂ν = 0 →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c8 / k → a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β σ0 : ℝ, 0 < σ0 →
      c9 * (k : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤ β ^ 2 →
      (∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u) →
      ∀ x : EuclideanSpace ℝ (Fin k),
        (a / Real.sqrt n) / σ0 * Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x) ≤ c11 / k →
        smoothDensity n ν β x ≤
            Real.exp (-quadForm (smoothCov ν β)⁻¹ x x / 2 +
              (c12 * (a / Real.sqrt n) + c13 * (a / Real.sqrt n) / σ0 *
                ((k : ℝ) * Real.sqrt k + quadForm (smoothCov ν β)⁻¹ x x *
                  Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x)))) /
              Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) ∧
          Real.exp (-quadForm (smoothCov ν β)⁻¹ x x / 2 -
              (c12 * (a / Real.sqrt n) + c13 * (a / Real.sqrt n) / σ0 *
                ((k : ℝ) * Real.sqrt k + quadForm (smoothCov ν β)⁻¹ x x *
                  Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x)))) /
              Real.sqrt ((2 * Real.pi) ^ k * (smoothCov ν β).det) ≤
            smoothDensity n ν β x := by
  obtain ⟨cA, hcA, H21⟩ := UniformKIV.zaitsev_lemma_2_1
  obtain ⟨e0, e1, e2, e3, he0, he1, he2, he3, H32⟩ := UniformKIV.zaitsev_lemma_3_2
  obtain ⟨f1, f2, c7, hf1, hf2, hc7, H41⟩ := UniformKIV.zaitsev_lemma_4_1
  refine ⟨min (f1 / 2) (min (Real.exp (-1) / 2) (1 / (8 * c7))), 4 * f2 + 256 * c7 ^ 2,
    min (1 / e0) (1 / (2 * cA * e1)), 4 * c7, e3 + cA * e1 + 8 * c7,
    lt_min (by positivity) (lt_min (by positivity) (by positivity)), by positivity,
    lt_min (by positivity) (by positivity), by positivity, by positivity, ?_⟩
  intro k ν _ a hk ha hb h0 n hn hτ8 hτe β σ0 hσ0 hβ hD x hreg
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨τ, hτdef⟩ : ∃ τ, a / Real.sqrt n = τ := ⟨_, rfl⟩
  rw [hτdef] at hτ8 hτe hβ hreg ⊢
  have hτ0 : 0 < τ := by rw [← hτdef]; positivity
  have hlogτ : Real.log τ ≤ -1 := by
    have := Real.log_le_log hτ0 hτe; rwa [Real.log_exp] at this
  obtain ⟨L, hLdef⟩ : ∃ L, |Real.log τ| = L := ⟨_, rfl⟩
  rw [hLdef] at hβ
  have hL : 1 ≤ L := by rw [← hLdef, abs_of_neg (by linarith)]; linarith
  obtain ⟨Q, hQdef⟩ : ∃ Q, quadForm (smoothCov ν β)⁻¹ x x = Q := ⟨_, rfl⟩
  rw [hQdef] at hreg ⊢
  -- constants
  have hc8 : τ ≤ f1 / 2 / k ∧ τ ≤ Real.exp (-1) / 2 / k ∧ τ ≤ 1 / (8 * c7) / k := by
    refine ⟨le_trans hτ8 ?_, le_trans hτ8 ?_, le_trans hτ8 ?_⟩ <;>
      exact div_le_div_of_nonneg_right (by simp) hk0.le
  obtain ⟨hτf1, hτe2, hτc7⟩ := hc8
  have hdivk : ∀ {z : ℝ}, 0 ≤ z → z / k ≤ z := fun hz => div_le_self hz hk1
  have hτc7' : 8 * c7 * τ ≤ 1 := by
    have := le_trans hτc7 (hdivk (by positivity))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hτe' : 2 * τ ≤ Real.exp (-1) := by
    have := le_trans hτe2 (hdivk (by positivity)); linarith
  have hτ1 : 2 * τ ≤ 1 := le_trans hτe' (by
    have := Real.exp_le_exp.2 (show (-1 : ℝ) ≤ 0 by norm_num); rwa [Real.exp_zero] at this)
  have hβ2pos : 0 < β ^ 2 := lt_of_lt_of_le (by positivity) hβ
  have hβne : β ≠ 0 := by rintro rfl; simp at hβ2pos
  -- the enlarged σ
  obtain ⟨σs, hσsdef⟩ : ∃ σs, max σ0 |β| = σs := ⟨_, rfl⟩
  have hσle : σ0 ≤ σs := hσsdef ▸ le_max_left _ _
  have hβσ : |β| ≤ σs := hσsdef ▸ le_max_right _ _
  have hσs0 : 0 < σs := lt_of_lt_of_le hσ0 hσle
  have hqCD : ∀ u, quadForm (smoothCov ν β) u u = quadForm (covMat ν) u u + β ^ 2 * ‖u‖ ^ 2 :=
    fun u => by unfold smoothCov; exact Z61.qf_add_smul_one _ _ u
  have hDs : ∀ u : EuclideanSpace ℝ (Fin k), σs ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u := by
    intro u
    rcases max_cases σ0 |β| with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [← hσsdef, h1]; exact hD u
    · rw [← hσsdef, h1, sq_abs, hqCD]
      linarith [Z61.qf_nonneg ν hb u]
  have hDsym := Z61.smoothCov_isSymm ν β
  have hdD : 0 < (smoothCov ν β).det := Z61.det_pos_of_pd _ hDsym (by positivity) hDs
  obtain ⟨hw1, hw2⟩ := Z32.inv_vec hdD.ne'.isUnit x
  rw [hQdef] at hw2
  have hQ0 : 0 ≤ Q := by rw [← hw2]; exact le_trans (by positivity) (hDs _)
  have hregs : τ / σs * Real.sqrt Q ≤ min (1 / e0) (1 / (2 * cA * e1)) / k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) hreg
    exact div_le_div_of_nonneg_left hτ0.le hσ0 hσle
  have hregs' : τ / σs * Real.sqrt Q ≤ min (1 / e0) (1 / (2 * cA * e1)) :=
    le_trans hregs (hdivk (by positivity))
  -- Lemma 3.2: the saddle point
  have h32r : e0 * (a / Real.sqrt n) / σs * Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x) ≤ 1 := by
    rw [hτdef, hQdef]
    have := le_trans hregs' (min_le_left _ _)
    have e : e0 * τ / σs * Real.sqrt Q = e0 * (τ / σs * Real.sqrt Q) := by ring
    rw [e]
    calc e0 * (τ / σs * Real.sqrt Q) ≤ e0 * (1 / e0) := mul_le_mul_of_nonneg_left this he0.le
      _ = 1 := by field_simp
  obtain ⟨h, hsad, hη, hh1, -, hlog3⟩ := H32 k ν a ha hb h0 n hn β σs hσs0 hDs x h32r
  simp only [hτdef, hQdef] at hη hh1 hlog3
  -- tilt and centring
  have := Z61.tilt_prob ν hb ((Real.sqrt n)⁻¹ • h)
  have hbν := Z61.tilt_bound ν hb ((Real.sqrt n)⁻¹ • h)
  obtain ⟨hNp, hNb, hN0, hNcov⟩ := Z61.center_facts (tilt ν ((Real.sqrt n)⁻¹ • h)) hbν
  obtain ⟨μ, hμ⟩ : ∃ μ, meanVec (tilt ν ((Real.sqrt n)⁻¹ • h)) = μ := ⟨_, rfl⟩
  rw [hμ] at hNp hNb hN0 hNcov hsad
  obtain ⟨N, hN⟩ : ∃ N, ((tilt ν ((Real.sqrt n)⁻¹ • h)).map fun y => y - μ) = N := ⟨_, rfl⟩
  rw [hN] at hNp hNb hN0 hNcov
  haveI := hNp
  obtain ⟨G, hGdef⟩ : ∃ G, (n : ℝ) * Real.log (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ν) +
      β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h x = G := ⟨_, rfl⟩
  have hid : smoothDensity n ν β x = Real.exp G * smoothDensity n N β 0 := by
    rw [UniformKIV.smoothDensity_tilt n ν a hb β hβne h,
      UniformKIV.smoothDensity_shift n (tilt ν ((Real.sqrt n)⁻¹ • h)) β μ, hN, ← hGdef]
    have hM : 0 < ∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ν :=
      integral_exp_pos (Z21.intg hb (by fun_prop))
    have hz : x - β ^ 2 • h - Real.sqrt n • μ = 0 := by rw [← hsad]; abel
    rw [hz, add_sub_assoc, Real.exp_add, Real.exp_nat_mul, Real.exp_log hM]
  rw [hGdef] at hlog3
  have hGup : G ≤ -Q / 2 + e3 * τ / σs * (Q * Real.sqrt Q) := by
    have := (abs_le.1 hlog3).2; linarith
  have hGlo : -Q / 2 - e3 * τ / σs * (Q * Real.sqrt Q) ≤ G := by
    have := (abs_le.1 hlog3).1; linarith
  -- Lemma 2.1 for the tilt
  have hvn : ‖(Real.sqrt n)⁻¹ • h‖ * a = ‖h‖ * τ := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, ← hτdef]; ring
  obtain ⟨Hcov, -, -⟩ := H21 k ν a ha hb h0 ((Real.sqrt n)⁻¹ • h) (by rw [hvn]; exact hη)
  rw [hvn] at Hcov
  obtain ⟨ε, hεdef⟩ : ∃ ε, cA * (‖h‖ * τ) = ε := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [← hεdef]; positivity
  have hhn : σs * ‖h‖ ≤ e1 * Real.sqrt Q := by
    refine le_trans ?_ hh1
    rw [← Real.sqrt_sq (by positivity : 0 ≤ σs * ‖h‖)]
    exact Real.sqrt_le_sqrt (by rw [mul_pow]; exact hDs h)
  have hεb : ε ≤ cA * e1 * τ * Real.sqrt Q / σs := by
    rw [← hεdef, le_div_iff₀ hσs0]
    have := mul_le_mul_of_nonneg_left hhn (by positivity : 0 ≤ cA * τ)
    calc cA * (‖h‖ * τ) * σs = cA * τ * (σs * ‖h‖) := by ring
      _ ≤ cA * τ * (e1 * Real.sqrt Q) := this
      _ = cA * e1 * τ * Real.sqrt Q := by ring
  have hεhalf : ε ≤ 1 / 2 := by
    refine le_trans hεb ?_
    have h2 := le_trans hregs' (min_le_right _ _)
    have e : cA * e1 * τ * Real.sqrt Q / σs = cA * e1 * (τ / σs * Real.sqrt Q) := by ring
    rw [e]
    calc cA * e1 * (τ / σs * Real.sqrt Q) ≤ cA * e1 * (1 / (2 * cA * e1)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / 2 := by field_simp
  have hcmp : ∀ u, (1 - ε) * quadForm (smoothCov ν β) u u ≤ quadForm (smoothCov N β) u u ∧
      quadForm (smoothCov N β) u u ≤ (1 + ε) * quadForm (smoothCov ν β) u u := by
    intro u
    have hc := Hcov u u
    rw [mul_assoc (cA * (‖h‖ * τ)), Real.mul_self_sqrt (Z61.qf_nonneg ν hb u), hεdef] at hc
    have hDq := hqCD u
    have hDtq : quadForm (smoothCov N β) u u =
        quadForm (covMat (tilt ν ((Real.sqrt n)⁻¹ • h))) u u + β ^ 2 * ‖u‖ ^ 2 := by
      unfold smoothCov; rw [hNcov]; exact Z61.qf_add_smul_one _ _ u
    have hb2 : 0 ≤ β ^ 2 * ‖u‖ ^ 2 := by positivity
    exact Z61.cmp hDq hDtq hc (Z61.qf_nonneg ν hb u) hb2 hε0
  have hDt : ∀ u : EuclideanSpace ℝ (Fin k), (σs / 2) ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov N β) u u := by
    intro u
    have h1 := (hcmp u).1
    have h2 := hDs u
    have h4 : 0 ≤ σs ^ 2 * ‖u‖ ^ 2 := by positivity
    have h3 : 0 ≤ (1 / 2 - ε) * quadForm (smoothCov ν β) u u :=
      mul_nonneg (by linarith) (le_trans h4 h2)
    have e : (σs / 2) ^ 2 * ‖u‖ ^ 2 = σs ^ 2 * ‖u‖ ^ 2 / 4 := by ring
    rw [e]; linarith
  have hdet := Z51.det_cmp (Z61.smoothCov_isSymm N β) hDsym (by positivity : 0 < σs ^ 2) hDs
    (by linarith : 0 ≤ 1 - ε) (fun u => (hcmp u).1) (fun u => (hcmp u).2)
  have hdDt : 0 < (smoothCov N β).det :=
    Z61.det_pos_of_pd _ (Z61.smoothCov_isSymm N β) (by positivity) hDt
  -- Lemma 4.1 for the centred conjugate law at 0
  have h2a : 2 * a / Real.sqrt n = 2 * τ := by rw [mul_div_assoc, hτdef]
  have hf2' : f2 * (k : ℝ) ^ 3 * (2 * a / Real.sqrt n) ^ 2 * |Real.log (2 * a / Real.sqrt n)| ≤
      β ^ 2 := by
    rw [h2a]
    have hl := Z51.log2tau hτ0 hτ1
    rw [hLdef] at hl
    have e : (4 * f2 + 256 * c7 ^ 2) * (k : ℝ) ^ 3 * τ ^ 2 * L =
        4 * f2 * k ^ 3 * τ ^ 2 * L + 256 * c7 ^ 2 * k ^ 3 * τ ^ 2 * L := by ring
    have h1 : 0 ≤ 256 * c7 ^ 2 * (k : ℝ) ^ 3 * τ ^ 2 * L := by positivity
    calc f2 * (k : ℝ) ^ 3 * (2 * τ) ^ 2 * |Real.log (2 * τ)| ≤ f2 * k ^ 3 * (2 * τ) ^ 2 * L :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 4 * f2 * k ^ 3 * τ ^ 2 * L := by ring
      _ ≤ β ^ 2 := by linarith
  have hf1' : 2 * a / Real.sqrt n ≤ f1 / k := by
    rw [h2a]
    have : f1 / 2 / k = f1 / k / 2 := by ring
    linarith
  have H := H41 k N (2 * a) hk (by linarith) hNb hN0 n hn hf1' (by rw [h2a]; exact hτe') β (σs / 2)
    (by positivity) hf2' hDt 0
  rw [h2a] at H
  have hg0 : gaussDens (smoothCov N β) 0 = 1 / Real.sqrt ((2 * Real.pi) ^ k * (smoothCov N β).det) := by
    unfold gaussDens; rw [Z32.qf_zero_left]; simp
  rw [hg0] at H
  obtain ⟨y, hydef⟩ : ∃ y, c7 * ((k : ℝ) * Real.sqrt k * (2 * τ) / (σs / 2) + 2 * τ) = y := ⟨_, rfl⟩
  rw [hydef] at H
  have hy0 : 0 ≤ y := by rw [← hydef]; positivity
  have hyhalf : y ≤ 1 / 2 := by
    rw [← hydef]
    exact Z51.ybound hc7 (by linarith [sq_nonneg c7, hf2.le]) hk1 hτ0 hL hβ hβσ hτc7'
  have hSt : 0 < Real.sqrt ((2 * Real.pi) ^ k * (smoothCov N β).det) := Real.sqrt_pos.2 (by positivity)
  have hpt_up : smoothDensity n N β 0 ≤ (1 + y) / Real.sqrt ((2 * Real.pi) ^ k * (smoothCov N β).det) := by
    have := (abs_le.1 H).2
    rw [add_div]; linarith
  have hpt_lo : (1 - y) / Real.sqrt ((2 * Real.pi) ^ k * (smoothCov N β).det) ≤ smoothDensity n N β 0 := by
    have := (abs_le.1 H).1
    rw [sub_div]; linarith
  -- error budget
  obtain ⟨hE2, hE1⟩ := Z51.errb (σs := σs) (y := y) (ε := ε) he3.le hcA.le he1.le hc7.le hτ0.le hσ0 hσle
    hk0.le hQ0 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) rfl (Z51.k_sqrtQ hk0.le hQ0) hydef.symm hεb
  rw [hid]
  exact ⟨Z51.up51 hdD hε0 hεhalf hy0 hpt_up hdet.1 hGup hE1,
    Z51.lo51 hdD hdDt hε0 hy0 hyhalf hpt_lo hdet.2 hGlo hE2⟩
