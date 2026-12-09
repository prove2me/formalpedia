-- Prove2me | solution 1 for Noba2021.Bridges.localToGlobalJumpIntegrability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:24:55.603992+00:00
-- url     : https://prove2.me/submissions/fb2f7fe7-fe07-4b45-aded-925ab3fd4cc8

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_9b.hex_aa.Thm_Noba2021_Bridges_largeJumpIntegrableOnFirstMoment
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hμ : IsLevyMeasure μ) (f d : ℝ → ℝ)
    (hf : Cline1 f d) (x r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (g : ℝ → ℝ)
    (hg : IntegrableOn g {z : ℝ | |z| < r} μ)
    (hb : ∀ z, |z| < r → |jumpIntegrand f d x z| ≤ g z)
    (hlarge : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} μ) :
    Integrable (jumpIntegrand f d x) μ := by
  let S := {z : ℝ | |z| < r}
  let T := {z : ℝ | r ≤ |z| ∧ |z| < 1}
  let U := {z : ℝ | 1 ≤ |z|}
  have hSm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hTm : MeasurableSet T :=
    (measurableSet_le measurable_const measurable_abs).inter (measurableSet_lt measurable_abs measurable_const)
  have hc := hf.1
  have hmeas : Measurable (jumpIntegrand f d x) := by
    have ha : Measurable (fun z : ℝ => f (x + z)) := hc.measurable.comp
      (measurable_const.add measurable_id)
    have ht : Measurable (fun z : ℝ => if |z| < 1 then d x * z else 0) :=
      Measurable.ite (measurableSet_lt measurable_abs measurable_const)
        (measurable_const.mul measurable_id) measurable_const
    exact (ha.sub measurable_const).sub ht
  have hu : IntegrableOn (jumpIntegrand f d x) U μ :=
    Noba2021.Bridges.largeJumpIntegrableOnFirstMoment μ f d x hf hlarge
  have hs : IntegrableOn (jumpIntegrand f d x) S μ := by
    refine hg.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hSm] with z hz
    simpa only [Real.norm_eq_abs] using hb z hz
  have ht : IntegrableOn (jumpIntegrand f d x) T μ := by
    have hfin : IsFiniteMeasure (μ.restrict T) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono (show T ⊆ {z : ℝ | r ≤ |z|} from fun _ hz => hz.1))
        (hμ.measure_setOf_abs_ge_lt_top hr)
    letI := hfin
    obtain ⟨_,_,B,C,hB,_,hF⟩ := hf
    let K := B * (|x|+1)+C+|f x|+|d x|
    refine (integrable_const K).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hTm] with z hz
    change r ≤ |z| ∧ |z| < 1 at hz
    rw [Real.norm_eq_abs,jumpIntegrand,if_pos hz.2]
    have h₁ := abs_sub (f (x+z)-f x) (d x*z)
    have h₂ := abs_sub (f (x+z)) (f x)
    have h₃ := hF (x+z)
    have h₄ := mul_le_mul_of_nonneg_left (abs_add_le x z) hB.le
    have h₅ := mul_le_mul_of_nonneg_left hz.2.le (abs_nonneg (d x))
    rw [abs_mul] at h₁
    dsimp [K]
    nlinarith
  have hcover : S ∪ T ∪ U = univ := by
    ext z
    simp only [S,T,U,mem_union,mem_setOf_eq,mem_univ,iff_true]
    by_cases h : |z| < r
    · exact Or.inl (Or.inl h)
    · by_cases h1 : |z| < 1
      · exact Or.inl (Or.inr ⟨le_of_not_gt h,h1⟩)
      · exact Or.inr (le_of_not_gt h1)
  exact integrableOn_univ.mp (hcover ▸ (integrableOn_union.mpr ⟨integrableOn_union.mpr ⟨hs,ht⟩,hu⟩))
