-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.norm_gaussianInner_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:17:28.569612+00:00
-- url     : https://prove2.me/submissions/f3013a65-7e44-47b8-a2ee-6f7542f9763f

import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical

def Good (F : EuclideanSpace ℂ ι → ℂ) : Prop :=
  Continuous F ∧ ∃ C : ℝ, ∃ d : ℕ, 0 ≤ C ∧ ∀ v, ‖F v‖ ≤ C * (1 + ‖v‖) ^ d

lemma g_add {F G : EuclideanSpace ℂ ι → ℂ} (hF : Good F) (hG : Good G) : Good (F + G) := by
  obtain ⟨cf, C, d, hC, h⟩ := hF
  obtain ⟨cg, C', d', hC', h'⟩ := hG
  refine ⟨cf.add cg, C + C', max d d', add_nonneg hC hC', fun v => ?_⟩
  have h1 : (1:ℝ) ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h v).trans ?_) ((h' v).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC'

lemma g_mul {F G : EuclideanSpace ℂ ι → ℂ} (hF : Good F) (hG : Good G) : Good (F * G) := by
  obtain ⟨cf, C, d, hC, h⟩ := hF
  obtain ⟨cg, C', d', hC', h'⟩ := hG
  refine ⟨cf.mul cg, C * C', d + d', mul_nonneg hC hC', fun v => ?_⟩
  rw [Pi.mul_apply, norm_mul, pow_add]
  calc ‖F v‖ * ‖G v‖ ≤ (C * (1 + ‖v‖) ^ d) * (C' * (1 + ‖v‖) ^ d') :=
        mul_le_mul (h v) (h' v) (norm_nonneg _) (mul_nonneg hC (by positivity))
    _ = _ := by ring

lemma g_const (a : ℂ) : Good (fun _ : EuclideanSpace ℂ ι => a) :=
  ⟨continuous_const, ‖a‖, 0, norm_nonneg _, fun _ => by simp⟩

lemma g_poly (p : MvPolynomial ι ℂ) : Good (paPF p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : paPF (MvPolynomial.C a : MvPolynomial ι ℂ) = fun _ => a := by funext v; simp [paPF]
    rw [this]; exact g_const a
  | add p q hp hq =>
    have : paPF (p+q) = paPF p + paPF q := by funext v; simp [paPF]
    rw [this]; exact g_add hp hq
  | mul_X p j hp =>
    have : paPF (p * MvPolynomial.X j) = paPF p * fun v => v j := by
      funext v; simp [paPF]
    rw [this]
    refine g_mul hp ⟨(EuclideanSpace.proj (𝕜 := ℂ) j).continuous, 1, 1, zero_le_one, fun v => ?_⟩
    rw [one_mul, pow_one]
    exact (PiLp.norm_apply_le v j).trans (le_add_of_nonneg_left zero_le_one)

lemma g_mem {c : ℕ} {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c) : Good F := by
  unfold paPoly at hF
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨α, _, rfl⟩ := hx; exact g_poly _
  | zero => exact g_const 0
  | add x y _ _ hx hy => exact g_add hx hy
  | smul a x _ hx => exact g_mul (g_const a) hx

lemma g_int {q : ℕ} (hq : 1 ≤ q) {F : EuclideanSpace ℂ ι → ℂ} (hF : Good F) :
    Integrable (fun v => F v * (paW q v : ℂ)) := by
  obtain ⟨cf, C, d, hC, h⟩ := hF
  have hg : Integrable (fun v : EuclideanSpace ℂ ι => Real.exp (-(1:ℝ) * ‖v‖ ^ 2)) := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℂ ι) (b := ((1 : ℝ) : ℂ))
      (by simp) 0 0
    refine h.norm.congr (Filter.Eventually.of_forall fun z => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  have hc : Continuous (fun v => F v * (paW q v : ℂ)) := by
    unfold paW; exact cf.mul (by fun_prop)
  refine (hg.const_mul (C * Real.exp ((d:ℝ)^2/4))).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ paW q v by unfold paW; positivity)]
  have hw : paW q v ≤ Real.exp (-2 * ‖v‖^2) := by
    unfold paW
    apply Real.exp_le_exp.mpr
    have h3 : (2:ℝ) ≤ q * Real.pi := by
      have : (1:ℝ) ≤ q := by exact_mod_cast hq
      nlinarith [Real.pi_gt_three]
    nlinarith [sq_nonneg ‖v‖]
  have h1 : (1 + ‖v‖)^d ≤ Real.exp (d * ‖v‖) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) _
  calc ‖F v‖ * paW q v ≤ (C * Real.exp (d * ‖v‖)) * Real.exp (-2 * ‖v‖^2) :=
        mul_le_mul ((h v).trans (mul_le_mul_of_nonneg_left h1 hC)) hw (by unfold paW; positivity) (by positivity)
    _ ≤ C * Real.exp ((d:ℝ)^2/4) * Real.exp (-(1:ℝ) * ‖v‖ ^ 2) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
        nlinarith [sq_nonneg (‖v‖ - d/2)]

lemma g_conj {F : EuclideanSpace ℂ ι → ℂ} (hF : Good F) : Good (fun v => (starRingEnd ℂ) (F v)) := by
  obtain ⟨cf, C, d, hC, h⟩ := hF
  exact ⟨Complex.continuous_conj.comp cf, C, d, hC, fun v => by simpa using h v⟩

lemma g_ip {q : ℕ} (hq : 1 ≤ q) {F G : EuclideanSpace ℂ ι → ℂ} (hF : Good F) (hG : Good G) :
    Integrable (fun v => F v * (starRingEnd ℂ) (G v) * (paW q v : ℂ)) :=
  g_int hq (g_mul hF (g_conj hG))

lemma g_sq {q : ℕ} (hq : 1 ≤ q) {F : EuclideanSpace ℂ ι → ℂ} (hF : Good F) :
    Integrable (fun v => ‖F v‖ ^ 2 * paW q v) := by
  refine (g_ip hq hF hF).norm.congr (Filter.Eventually.of_forall fun v => ?_)
  simp only []
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ paW q v by unfold paW; positivity), sq]

lemma pn_sq {q : ℕ} {F : EuclideanSpace ℂ ι → ℂ} : (paIP q F F).re = ∫ v, ‖F v‖ ^ 2 * paW q v := by
  have : paIP q F F = ((∫ v, ‖F v‖ ^ 2 * paW q v : ℝ) : ℂ) := by
    unfold paIP
    rw [← integral_complex_ofReal]
    congr 1; funext v
    rw [Complex.mul_conj']; push_cast; ring
  rw [this, Complex.ofReal_re]

theorem _root_.solution {q c : ℕ} (hq : 1 ≤ q) {F G : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c)
    (hG : G ∈ paPoly c) : ‖paIP q F G‖ ≤ paN q F * paN q G  := by
  have gF := g_mem hF
  have gG := g_mem hG
  have hw : ∀ v : EuclideanSpace ℂ ι, 0 ≤ paW q v := fun v => by unfold paW; positivity
  have hm : ∀ H : EuclideanSpace ℂ ι → ℂ, Good H → MeasureTheory.MemLp (fun v => ‖H v‖ * Real.sqrt (paW q v)) (ENNReal.ofReal 2) volume := by
    intro H hH
    have hc : Continuous (fun v => ‖H v‖ * Real.sqrt (paW q v)) := by
      unfold paW; exact hH.1.norm.mul (by fun_prop)
    rw [show ENNReal.ofReal 2 = 2 by simp, memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    refine (g_sq hq hH).congr (Filter.Eventually.of_forall fun v => ?_)
    simp only []
    rw [mul_pow, Real.sq_sqrt (hw v)]
  have key := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun v => mul_nonneg (norm_nonneg (F v)) (Real.sqrt_nonneg (paW q v)))
    (Filter.Eventually.of_forall fun v => mul_nonneg (norm_nonneg (G v)) (Real.sqrt_nonneg (paW q v))) (hm F gF) (hm G gG)
  have e2 : ∀ H : EuclideanSpace ℂ ι → ℂ, (∫ v, (‖H v‖ * Real.sqrt (paW q v)) ^ (2:ℝ)) ^ (1/(2:ℝ)) = paN q H := by
    intro H
    unfold paN
    rw [pn_sq, Real.sqrt_eq_rpow]
    congr 2; funext v
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw v)]
  rw [e2, e2] at key
  refine le_trans ?_ key
  unfold paIP
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext v
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (hw v)]
  have := Real.mul_self_sqrt (hw v)
  linear_combination (-‖F v‖ * ‖G v‖) * this
