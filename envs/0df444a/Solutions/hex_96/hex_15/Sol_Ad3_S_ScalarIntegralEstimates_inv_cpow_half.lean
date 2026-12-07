-- Prove2me | solution 1 for Ad3.S.ScalarIntegralEstimates.inv_cpow_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:41.75438+00:00
-- url     : https://prove2.me/submissions/a62dc8ca-0036-4d2b-98fb-6f5c0c80d7d7

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_9a.hex_e9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_ScalarIntegralEstimates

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
open Ad3.S.ScalarIntegralEstimates
namespace Ad3.S.ScalarIntegralEstimates
theorem _root_.solution (X : ℂ) (hX : 0 < X.re) : X⁻¹ ^ (-(1 / 2 : ℂ)) = X ^ (1 / 2 : ℂ) := by
  rw [Complex.inv_cpow X _ (by rw [Ne, Complex.arg_eq_pi_iff]; intro h; linarith [h.1]),
    Complex.cpow_neg, inv_inv]
end Ad3.S.ScalarIntegralEstimates
