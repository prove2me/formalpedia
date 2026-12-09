-- Prove2me | solution 1 for Noba2021.Bridges.bvGeneratorUncompensated
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:23:01.3289+00:00
-- url     : https://prove2.me/submissions/88acb252-367f-4299-8316-f8af52390cdf

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hBV : BV M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (d e : ℝ → ℝ) (x : ℝ) :
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    let J (x : ℝ) := ∫ z, w (x+z)-w x ∂M.ν
    generator M w d e x=b*d x+J x := by
  dsimp only
  let S := {z : ℝ | |z|<1}
  let c := S.indicator (fun z : ℝ => z)
  have hSm : MeasurableSet S := measurableSet_lt measurable_abs measurable_const
  have hS : IntegrableOn (fun z : ℝ => |z|) S M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr hBV.2⟩
  have hL : Integrable (fun z => |z|) M.ν := by
    have H : Sᶜ = {z : ℝ | 1≤|z|} := by ext z; simp [S,not_lt]
    rw [← H] at hBig
    simpa only [union_compl_self,integrableOn_univ] using hS.union hBig
  have hI : IntegrableOn (fun z : ℝ => z) S M.ν := hS.mono'
    measurable_id.aestronglyMeasurable (Eventually.of_forall (fun _ => by rw [Real.norm_eq_abs]))
  have hc : Integrable c M.ν := (integrable_indicator_iff hSm).mpr hI
  have hW : Integrable (fun z => w (x+z)-w x) M.ν := (hL.const_mul (L:ℝ)).mono'
    ((hw.continuous.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).aestronglyMeasurable
    (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hw.norm_sub_le (x+z) x))
  have hEq : jumpIntegrand w d x = fun z => w (x+z)-w x-d x*c z := by
    funext z; unfold jumpIntegrand c
    by_cases hz : |z|<1 <;> simp [hz,S]
  unfold generator
  rw [hBV.1,NNReal.coe_zero,zero_div,zero_mul,add_zero,hEq,
    integral_sub hW (hc.const_mul (d x)),integral_const_mul,
    show (∫ z, c z ∂M.ν)=∫ z in S,z ∂M.ν from integral_indicator hSm]
  ring
