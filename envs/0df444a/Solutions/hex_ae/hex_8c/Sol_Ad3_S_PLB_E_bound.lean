-- Prove2me | solution 1 for Ad3.S.PLB.E_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:13:47.107065+00:00
-- url     : https://prove2.me/submissions/6ad7e06b-e4b7-46d6-9788-52b52e30624f

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
import Theorems.hex_fa.hex_6e.Thm_Ad3_S_PLB_trap_bound
import Theorems.hex_5a.hex_d5.Thm_Ad3_S_PLB_cast1
import Theorems.hex_a6.hex_c1.Thm_Ad3_S_PLB_cast2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open MeasureTheory Complex CongruenceSubgroup Filter Topology NumberField IsDedekindDomain
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped MatrixGroups ModularForm Modular ComplexConjugate Real ArithmeticFunction.Moebius NumberTheorySymbols
open Ad3 Ad3.S
open Ad3.S.PLB
namespace Ad3.S.PLB
theorem _root_.solution (k : ℕ) (s : ℂ) (hs : -2 ≤ s.re) :
    ‖E k s‖ ≤ 1 / 2 * (‖s - 1‖ * (‖s‖ * (‖s + 1‖ * ((k : ℝ) + 1) ^ (-s.re - 2)))) := by
  have := trap_bound ((k : ℝ) + 1) (by positivity) s hs
  unfold E v W
  rw [cast1, cast2]
  exact this
end Ad3.S.PLB
