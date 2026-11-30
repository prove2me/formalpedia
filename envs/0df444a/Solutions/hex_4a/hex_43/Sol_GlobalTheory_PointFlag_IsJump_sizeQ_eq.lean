-- Prove2me | solution 1 for GlobalTheory.PointFlag.IsJump.sizeQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:53:11.051675+00:00
-- url     : https://prove2.me/submissions/46ce4eab-b3e1-4b9d-b4b4-605cca5db7b5

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_aa.hex_50.Thm_GlobalTheory_PointFlag_isSat_of_le
import Theorems.hex_3a.hex_89.Thm_GlobalTheory_PointFlag_stepLe_le
import Theorems.hex_94.hex_10.Thm_GlobalTheory_PointFlag_sizeQ_le
import Theorems.hex_4f.hex_12.Thm_GlobalTheory_PointFlag_IsJump_large
import Theorems.hex_35.hex_04.Thm_GlobalTheory_CountSteps_isSat_of_le
import Theorems.hex_0e.hex_17.Thm_GlobalTheory_T_canonicalLatticeFiltration_size_properties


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
namespace IsJump
theorem _root_.solution {t : ℝ} (h : IsJump I x t) :
    sizeQ (bas I) (frm I x) (stepLe I x t) (stepLt I x t) = t := by
  have H := GlobalTheory.T.canonicalLatticeFiltration_size_properties I x t h.1
  refine le_antisymm ?_ (H.2.2.2.2.2.2.2.1 _ h.2 (stepLe_le I x t))
  exact (sizeQ_le I x (stepLe_le I x t) (isSat_of_le _ _ H.2.1 h.2.le (stepLe_le I x t)) h.2.ne).trans
    (h.large I x).le
end IsJump
end GlobalTheory.PointFlag
