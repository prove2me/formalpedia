-- Prove2me | solution 1 for Ad3.S.PLB.hd_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:42.745262+00:00
-- url     : https://prove2.me/submissions/e1ab6542-67f4-450e-a1e2-6d426f44a736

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
namespace Ad3.S.PLB
theorem _root_.solution (b c d : ℂ) (hd : d = c - 1) {t : ℝ} (h : b - t ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => (b - t) ^ c) (-(c * (b - t) ^ d)) t := by
  have h1 : HasDerivAt (fun w : ℂ => b - w) (-1) (t : ℂ) := (hasDerivAt_id' (x := (t : ℂ))).const_sub b
  have h3 := (h1.cpow_const (c := c) h).comp_ofReal
  rw [mul_neg_one, ← hd] at h3
  exact h3
end Ad3.S.PLB
