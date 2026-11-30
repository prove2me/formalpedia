-- Prove2me | solution 1 for integral_sq_weight_greenPotD_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:17:37.446332+00:00
-- url     : https://prove2.me/submissions/a7aee2c2-5102-4da1-b928-39f3ecb469d6

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_4a.hex_13.Thm_memLp_greenPotD

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution {b : ℂ → ℝ} {B : ℝ} (hb : Measurable b)
    (hB : ∀ η ∈ ball (0 : ℂ) 1, |b η| ≤ B) {r : ℂ → ℝ} (hr : MemLp r 2 (volume.restrict (ball (0 : ℂ) 1)))
    (hrm : StronglyMeasurable r) :
    MemLp (fun x => b x * greenPotD r x) 2 (volume.restrict (ball (0 : ℂ) 1)) ∧
    ∫ x in ball (0 : ℂ) 1, (b x * greenPotD r x) ^ 2 ≤
      (B * √(volume.real (ball (0 : ℂ) 1)) * √greenL2Const) ^ 2 *
        ∫ x in ball (0 : ℂ) 1, r x ^ 2 := by
  have hm := memLp_mul_weight hb hB (memLp_greenPotD hr hrm)
  refine ⟨hm, ?_⟩
  have hI : 0 ≤ ∫ x in ball (0 : ℂ) 1, r x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (mem_ball_self one_pos))
  have hpt : ∀ x ∈ ball (0 : ℂ) 1, (b x * greenPotD r x) ^ 2 ≤
      B ^ 2 * (greenL2Const * ∫ x in ball (0 : ℂ) 1, r x ^ 2) := by
    intro x hx
    have h1 := abs_greenPotD_le hr (mem_ball_zero_iff.1 hx).le
    have hc0 : 0 ≤ greenL2Const := by
      unfold greenL2Const; exact setIntegral_nonneg measurableSet_ball fun y _ => by
        unfold gBound; positivity
    have h2 : (b x * greenPotD r x) ^ 2 = |b x| ^ 2 * |greenPotD r x| ^ 2 := by
      rw [mul_pow, sq_abs, sq_abs]
    rw [h2]
    refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hB x hx) 2) ?_ (by positivity)
      (by positivity)
    calc |greenPotD r x| ^ 2 ≤ (√greenL2Const * √(∫ x in ball (0 : ℂ) 1, r x ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt hI]
  have hc0 : 0 ≤ greenL2Const := by
    unfold greenL2Const; exact setIntegral_nonneg measurableSet_ball fun y _ => by
      unfold gBound; positivity
  calc ∫ x in ball (0 : ℂ) 1, (b x * greenPotD r x) ^ 2
      ≤ ∫ x in ball (0 : ℂ) 1, B ^ 2 * (greenL2Const * ∫ x in ball (0 : ℂ) 1, r x ^ 2) :=
        setIntegral_mono_on hm.integrable_sq (integrableOn_const measure_ball_lt_top.ne)
          measurableSet_ball hpt
    _ = _ := by
        rw [setIntegral_const, smul_eq_mul, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt hc0]
        ring
