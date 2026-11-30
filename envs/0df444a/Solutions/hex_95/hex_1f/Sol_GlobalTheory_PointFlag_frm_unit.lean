-- Prove2me | solution 1 for GlobalTheory.PointFlag.frm_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:07:14.313265+00:00
-- url     : https://prove2.me/submissions/fed8d534-a2fd-47fa-bd4b-3cd694da109b

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_8f.hex_83.Thm_GlobalTheory_NearLowerCompare_frm_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.PointFlag
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.PointFlag
theorem _root_.solution : ∀ w, IsUnit (frm I x w).det := GlobalTheory.NearLowerCompare.frm_isUnit I x
end GlobalTheory.PointFlag
