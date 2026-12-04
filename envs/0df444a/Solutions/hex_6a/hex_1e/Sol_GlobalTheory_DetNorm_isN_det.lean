-- Prove2me | solution 1 for GlobalTheory.DetNorm.isN_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:29:30.994921+00:00
-- url     : https://prove2.me/submissions/29eeed8f-c805-4c14-83f4-07282b1b394e

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ChainMatrices
import Definitions.hex_94.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDecompChainSpaceDefiniteAddNormalFrame
import Definitions.hex_23.hex_f1.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Adelic
import Definitions.hex_47.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneTmulSmulEqAddOfAlgebraMapEqAdd
import Theorems.hex_99.hex_c8.Thm_GlobalTheory_DetNorm_sg_e
import Theorems.hex_56.hex_fa.Thm_GlobalTheory_DetNorm_unit_norm
import Theorems.hex_e6.hex_46.Thm_GlobalTheory_DetNorm_det_ratM
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_DetNorm_star_det
import Theorems.hex_12.hex_35.Thm_GlobalTheory_DetNorm_norm_of_gram
import Theorems.hex_d8.hex_03.Thm_Formalism_FN_unit_norm
import Theorems.hex_aa.hex_06.Thm_GlobalTheory_StdFrames_exists_base
import Theorems.hex_b7.hex_35.Thm_GlobalTheory_StdFrames_isSD_one
import Theorems.hex_39.hex_6f.Thm_GlobalTheory_StdFrames_sg_sg
import Theorems.hex_f4.hex_c5.Thm_GlobalTheory_StdFrames_unimod_of_isSD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.DetNorm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdFrames GlobalTheory.IndefiniteRowSideFullHecke.ChainMatrices Formalism.BasicNotions.Examples₂ Formalism.IndefR.Datum
variable {D : D7}
namespace GlobalTheory.DetNorm
theorem _root_.solution (V : HSp D) : IsN D V.gram.det := by
  obtain ⟨β, hβ⟩ := exists_base V
  have := norm_of_gram (sg D) sg_sg (OA D) (fun _ _ => unit_norm) (ratM V.gram)
    (by rw [det_ratM, sg_e, star_det]) β (unimod_of_isSD (isSD_one hβ))
  rwa [det_ratM] at this
end GlobalTheory.DetNorm
