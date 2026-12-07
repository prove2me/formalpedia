-- Prove2me | solution 1 for Ad3.S.PLB.hv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:35.832056+00:00
-- url     : https://prove2.me/submissions/279e3fdf-cb6b-404a-afbb-af6067221578

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
import Theorems.hex_a0.hex_17.Thm_Ad3_S_PLB_nv
import Theorems.hex_be.hex_ce.Thm_Ad3_S_PLB_sumr
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
theorem _root_.solution (s : ℂ) (hs : 1 < s.re) : Summable fun k => ‖v k s‖ :=
  (sumr (-s.re) (by linarith)).congr (fun k => (nv k s).symm)
end Ad3.S.PLB
