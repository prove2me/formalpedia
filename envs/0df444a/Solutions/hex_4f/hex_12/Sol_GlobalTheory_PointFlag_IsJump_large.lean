-- Prove2me | solution 1 for GlobalTheory.PointFlag.IsJump.large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:43.285026+00:00
-- url     : https://prove2.me/submissions/66c36a11-a9d8-4a58-b9db-f6de9093c6c9

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e4.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizePropertiesStatement
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Theorems.hex_3a.hex_89.Thm_GlobalTheory_PointFlag_stepLe_le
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
theorem _root_.solution {t : ℝ} (h : IsJump I x t) : largestSize (bas I) (frm I x) (stepLe I x t) = t := by
  have h0 : stepLe I x t ≠ ⊥ := ne_bot_of_gt h.2
  refine le_antisymm ((GlobalTheory.T.canonicalLatticeFiltration_size_properties I x t h.1).2.2.2.2.1 h0) (not_lt.1 fun hlt => ?_)
  exact h.2.not_ge (le_sSup ⟨stepLe_le I x t, h0, hlt⟩)
end IsJump
end GlobalTheory.PointFlag
