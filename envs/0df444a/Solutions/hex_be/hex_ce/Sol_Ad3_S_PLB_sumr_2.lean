-- Prove2me | solution 2 for Ad3.S.PLB.sumr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:04:37.484663+00:00
-- url     : https://prove2.me/submissions/f660618a-c9d4-479e-930b-d1131efc3573

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_be.hex_0c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_SecondDifferenceCpowBound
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
theorem solution (p : ℝ) (hp : p < -1) : Summable fun k : ℕ => ((k : ℝ) + 1) ^ p := by
  have h : Summable fun n : ℕ => (n : ℝ) ^ p := Real.summable_nat_rpow.mpr hp
  simpa only [Function.comp_def, Nat.cast_succ] using h.comp_injective Nat.succ_injective
