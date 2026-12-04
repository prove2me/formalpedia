-- Prove2me | solution 1 for GlobalTheory.WachExp.norm_root_sub_one_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:27:46.537623+00:00
-- url     : https://prove2.me/submissions/cdf787db-9587-4bc8-a514-9f007481759a

import Mathlib
import Definitions.hex_b4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvrComplete
import Definitions.hex_c9.hex_6d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocE
import Definitions.hex_01.hex_de.Def_Formalism_PieriBlockIdeals_LemmaWFromLattice
import Definitions.hex_2e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBinomial
import Definitions.hex_05.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BoundedOnFramesIffIntegralOnFrames
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Theorems.hex_d8.hex_99.Thm_GlobalTheory_HWL_Ser_norm_sub_one_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc IsLocalRing
open GlobalTheory GlobalTheory.WachExp
open PowerSeries
variable {l : ℕ} [Fact l.Prime] (LL : FinExt l)
namespace GlobalTheory.WachExp
theorem _root_.solution {z : ↥LL.1} (hz : z ^ l = 1) : ‖(((z - 1 : ↥LL.1)) : Om l)‖ < 1 := by
  have h : ((z : Om l)) ^ l ^ 1 = 1 := by
    rw [pow_one]; exact_mod_cast congrArg (fun y : ↥LL.1 => (y : Om l)) hz
  have := GlobalTheory.HWL.Ser.norm_sub_one_lt h
  push_cast
  exact this
end GlobalTheory.WachExp
