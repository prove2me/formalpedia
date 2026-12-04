-- Prove2me | solution 1 for Formalism.L2.S.Pv.SecW.conj_bev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T19:05:29.725305+00:00
-- url     : https://prove2.me/submissions/0be0bccc-aeb7-4362-b3a9-548fcd4a7ac8

import Mathlib
import Definitions.hex_f3.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SecWFrame
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_40.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_SecWLoc
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.SecW
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.NH
variable {n r k : ℕ}
variable {sc T T' : ℝ} {c : Fin (r + 1) → ℂ}
namespace Formalism.L2.S.Pv.SecW
theorem _root_.solution (T T' : ℝ) (c : Fin (r + 1) → ℂ) : conj (bev T T' c) = bev T T' c := Complex.conj_ofReal _
end Formalism.L2.S.Pv.SecW
