-- Prove2me | solution 1 for GroundTheory.Global.adeleMeasure_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:29:18.541618+00:00
-- url     : https://prove2.me/submissions/f5fbfb02-5700-4021-8a42-2c3b7abc554f

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Theorems.hex_c4.hex_d3.Thm_GroundTheory_Global_map_smul_adeleMeasure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace IsDedekindDomain
  MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (a : IdeleGroup K) (E : Set 𝔸[K]) :
    adeleMeasure K (a • E) = ENNReal.ofReal (IdeleGroup.ideleModule K a : ℝ) * adeleMeasure K E := by
  have hE : ((adeleMeasure K).map (fun x ↦ a⁻¹ • x)) E =
      (ENNReal.ofReal ((IdeleGroup.ideleModule K a⁻¹ : ℝ))⁻¹ • adeleMeasure K) E := by
    rw [map_smul_adeleMeasure]
  have hm := (Homeomorph.smul a⁻¹).toMeasurableEquiv.map_apply (μ := adeleMeasure K) E
  rw [show ⇑(Homeomorph.smul a⁻¹).toMeasurableEquiv = fun x : 𝔸[K] ↦ a⁻¹ • x from rfl] at hm
  rw [hm, Measure.smul_apply, smul_eq_mul] at hE
  have h := hE
  rw [← Set.preimage_smul_inv]
  convert h using 2
  rw [map_inv, Positive.coe_inv, inv_inv]
end GroundTheory.Global
