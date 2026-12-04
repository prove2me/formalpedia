-- Prove2me | solution 1 for GroundTheory.Global.summable_norm_smul_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:53:54.781552+00:00
-- url     : https://prove2.me/submissions/005e5f98-8425-4bf2-b1e7-bd3b85b0d612

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Theorems.hex_4b.hex_02.Thm_GroundTheory_Global_summable_norm_algebraMap_of_mem_schwartzBruhat
import Theorems.hex_d2.hex_16.Thm_GroundTheory_Global_comp_smul_mem_schwartzBruhat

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
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (a : IdeleGroup K) {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) : Summable fun ξ : K ↦ ‖F (a • algebraMap K 𝔸[K] ξ)‖ :=
  summable_norm_algebraMap_of_mem_schwartzBruhat (F := fun x ↦ F (a • x))
    (comp_smul_mem_schwartzBruhat a hF)
end GroundTheory.Global
