-- Prove2me | solution 1 for GlobalTheory.bwdDiff_chiPic_eq_chiPic_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:08:59.641237+00:00
-- url     : https://prove2.me/submissions/a73f8d07-d765-473e-a502-247b68b9aac1

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_05.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsMvPolynomialOfIteratedBackwardDifferenceVa
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallySubsingletonCohTwistZOfIsProjOver
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Theorems.hex_f9.hex_01.Thm_GlobalTheory_bwdDiff_apply
import Theorems.hex_75.hex_e9.Thm_GlobalTheory_chiPic_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.Twist GlobalTheory.CechPic
universe v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type v} [Field k] [Algebra k Γ(X, ⊤)] {F : X.Modules}
namespace GlobalTheory
theorem _root_.solution {L : LB X} (hL : L.IsLB) (s : L.Sec) [Mono (cutHom F hL s)]
    (h : FiniteCohTwists k F) : bwdDiff (cls L hL) (chiPic k F) = chiPic k (cut F hL s) := by
  funext c
  have e := congrFun (chiPic_shortExact (shortExact_cutComplex F hL s)
    (h.twist (isLB_lbZPow hL (-1))) (h.cut hL s)) c
  change chiPic k F c = chiPic k (twist F (lbZPow L (-1))) c + chiPic k (cut F hL s) c at e
  rw [chiPic_twist k F (isLB_lbZPow hL (-1)), cls_lbZPow hL, neg_one_zsmul, neg_add_eq_sub] at e
  rw [bwdDiff_apply, e, add_sub_cancel_left]
end GlobalTheory
