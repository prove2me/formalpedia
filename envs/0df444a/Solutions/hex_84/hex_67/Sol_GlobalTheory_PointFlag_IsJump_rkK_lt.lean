-- Prove2me | solution 1 for GlobalTheory.PointFlag.IsJump.rkK_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:45:09.482395+00:00
-- url     : https://prove2.me/submissions/50b79499-3bfd-43e2-80e4-d69e0802dada

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_aa.hex_50.Thm_GlobalTheory_PointFlag_isSat_of_le
import Theorems.hex_f0.hex_82.Thm_GlobalTheory_PointFlag_rkK_lt
import Theorems.hex_12.hex_7a.Thm_GlobalTheory_PointFlag_fg_of_le
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_PointFlag_frm_unit
import Theorems.hex_3a.hex_89.Thm_GlobalTheory_PointFlag_stepLe_le
import Theorems.hex_35.hex_04.Thm_GlobalTheory_CountSteps_isSat_of_le
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit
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
theorem _root_.solution {t : ℝ} (h : IsJump I x t) : rkK (stepLt I x t) < rkK (stepLe I x t) :=
  GlobalTheory.PointFlag.rkK_lt _ _ (frm_unit I x) (fg_of_le I x (stepLe_le I x t))
    (isSat_of_le _ _ (GlobalTheory.T.canonicalLatticeFiltration_size_properties I x t h.1).2.1 h.2.le (stepLe_le I x t)) h.2.ne
end IsJump
end GlobalTheory.PointFlag
