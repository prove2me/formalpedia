-- Prove2me | solution 1 for Noba2021.lemma5_7
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:48:13.62582+00:00
-- url     : https://prove2.me/submissions/de7bff10-502e-4c46-b357-183ee484e974

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_bb.hex_f0.Thm_Noba2021_finite_first_moment
import Theorems.hex_04.hex_de.Thm_Noba2021_generator_integrable
import Theorems.hex_7e.hex_34.Thm_Noba2021_generator_continuous
import Theorems.hex_28.hex_45.Thm_Noba2021_lemma5_6
import Theorems.hex_09.hex_05.Thm_Noba2021_lemma5_5
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_ce.hex_0a.Thm_Noba2021_Bridges_interiorBarrierGeneratorAe
import Theorems.hex_1f.hex_da.Thm_Noba2021_Bridges_bvInteriorDensityCorrection
import Theorems.hex_f4.hex_e1.Thm_Noba2021_Bridges_gaussianGeneratorDensityCorrection
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
    let a := candidate M q β
    let w := v M q β a
    ∃ d e : ℝ → ℝ, Cline1 w d ∧ (¬ BV M → Cline2 w d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) ∧
      (∀ x ≥ a, d x = 1 ∧ e x = 0) ∧
      (∀ x ∈ Ioo 0 a, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x = 0) := by
  dsimp only
  let a := candidate M q β
  let w := v M q β a
  obtain ⟨d,e,h₁,h₂,hd,hOut⟩ := Noba2021.lemma5_6 P F M hM q hq hreg β hβ
  have hβ₀ : 0<β := zero_lt_one.trans hβ
  by_cases ha : 0<a
  swap
  · exact ⟨d,e,h₁,h₂,hd,hOut,fun x hx => (ha (hx.1.trans hx.2)).elim⟩
  have hs : Slopes w β := (Noba2021.lemma5_5 P F M hM q hq hreg β hβ).1
  let L : ℝ≥0 := ⟨β,hβ₀.le⟩
  have hw : LipschitzWith L w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |w x-w y|≤β*|x-y|
    exact (Noba2021.Bridges.controlSlopeConsequences w β hβ₀.le hs).1 x y
  have hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr
        ((Noba2021.finite_first_moment P F M).1.mp hM.2)⟩
  have hAE := Noba2021.Bridges.interiorBarrierGeneratorAe M hM hBig a q β ha hq hβ₀ d e h₁ h₂ hs
  by_cases hBV : BV M
  · obtain ⟨D,hD,hDb,hDa,hG⟩ := Noba2021.Bridges.bvInteriorDensityCorrection M hM hBV hBig w L hw
      d e a q β hβ.le h₁ hd (fun x hx => (hOut x hx).1) hAE
    have hTwo : ¬BV M → Cline2 w D e := fun h => (h hBV).elim
    exact ⟨D,e,hD,hTwo,hDb,fun x hx => ⟨hDa x hx,(hOut x hx).2⟩,
      fun x hx => ⟨Noba2021.generator_integrable P F M hM w D e hD hTwo x hx.1,hG x hx⟩⟩
  have hC := h₂ hBV
  by_cases hσ : 0<M.σ2
  · obtain ⟨E,hC',hEO,hG⟩ := Noba2021.Bridges.gaussianGeneratorDensityCorrection P F M hM hσ
      w d e q a hC (fun x hx => (hOut x hx).2) hAE
    exact ⟨d,E,hC'.1,fun _ => hC',hd,fun x hx => ⟨(hOut x hx).1,hEO x hx⟩,
      fun x hx => ⟨Noba2021.generator_integrable P F M hM w d E hC'.1 (fun _ => hC') x hx.1,hG x hx⟩⟩
  · have hσ₀ : M.σ2=0 := le_antisymm (le_of_not_gt hσ) bot_le
    let J (x : ℝ) := ∫ z, jumpIntegrand w d x z ∂M.ν
    have hJ : ContinuousOn J (Ioi 0) := (Noba2021.generator_continuous P F M hM w d e h₁ h₂).2 hBV
    have hG : ContinuousOn (fun x => generator M w d e x-q*w x) (Ioi 0) := by
      have H := ((hC.2.1.const_mul M.γ).add hJ).sub (h₁.1.continuousOn.const_mul q)
      have H' : ContinuousOn (fun x => M.γ*d x+J x-q*w x) (Ioi 0) := H
      simpa only [generator,hσ₀,NNReal.coe_zero,zero_div,zero_mul,add_zero,J] using H'
    have hEq := Measure.eqOn_open_of_ae_eq hAE isOpen_Ioo (hG.mono Ioo_subset_Ioi_self) continuousOn_const
    exact ⟨d,e,h₁,h₂,hd,hOut,
      fun x hx => ⟨Noba2021.generator_integrable P F M hM w d e h₁ h₂ x hx.1,hEq hx⟩⟩
