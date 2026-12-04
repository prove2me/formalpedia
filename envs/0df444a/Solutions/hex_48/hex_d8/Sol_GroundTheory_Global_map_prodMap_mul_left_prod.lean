-- Prove2me | solution 1 for GroundTheory.Global.map_prodMap_mul_left_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:08:04.003154+00:00
-- url     : https://prove2.me/submissions/e9acbdfd-98be-4ad3-825f-9478f0fe8cb2

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Theorems.hex_76.hex_6f.Thm_GroundTheory_Global_map_mul_left_infiniteAdeleMeasure
import Theorems.hex_29.hex_51.Thm_GroundTheory_Global_map_mul_left_finiteAdeleMeasure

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
theorem _root_.solution (b : (InfiniteAdeleRing K)ˣ) (c : (𝔸ᶠ[K])ˣ) :
    ((infiniteAdeleMeasure K).prod (finiteAdeleMeasure K)).map
      (Prod.map (fun y ↦ (b : InfiniteAdeleRing K) * y) (fun y ↦ (c : 𝔸ᶠ[K]) * y)) =
      (ENNReal.ofReal ‖((b⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K)‖ *
        ((∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((c⁻¹ : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) v‖₊ : ℝ≥0) : ℝ≥0∞)) •
        (infiniteAdeleMeasure K).prod (finiteAdeleMeasure K) := by
  rw [← map_prod_map _ _ (continuous_const_mul _).measurable (continuous_const_mul _).measurable,
    map_mul_left_infiniteAdeleMeasure, map_mul_left_finiteAdeleMeasure, prod_smul_left,
    prod_smul_right, smul_smul]
end GroundTheory.Global
