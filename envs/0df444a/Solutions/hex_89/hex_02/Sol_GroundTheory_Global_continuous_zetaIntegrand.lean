-- Prove2me | solution 1 for GroundTheory.Global.continuous_zetaIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:31:55.582809+00:00
-- url     : https://prove2.me/submissions/53c831b4-0d92-4a7e-b3c2-8787811a2dcb

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Theorems.hex_ed.hex_9e.Thm_GroundTheory_Global_continuous_ideleModule_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : Continuous F) (χ : HeckeCharacter K)
    (s : ℂ) :
    Continuous fun x : IdeleGroup K ↦ F x * (χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ s :=
  ((hF.comp Units.continuous_val).mul (continuous_subtype_val.comp χ.continuous_toIdele)).mul
    ((Complex.continuous_ofReal.comp continuous_ideleModule_val).cpow continuous_const
      fun x ↦ Complex.ofReal_mem_slitPlane.2 (ideleModule K x).2)
end GroundTheory.Global
