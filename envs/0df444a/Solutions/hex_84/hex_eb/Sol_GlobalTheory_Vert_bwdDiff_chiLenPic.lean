-- Prove2me | solution 1 for GlobalTheory.Vert.bwdDiff_chiLenPic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:03.660011+00:00
-- url     : https://prove2.me/submissions/d5a995e9-5595-40dd-bece-3e56d5b703ae

import Mathlib
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsFrameOfBijectiveStalk
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Theorems.hex_92.hex_bb.Thm_P2M_GlobalTheory_Vert_FiniteLenCoh_of_shortExact__7f46d5ea033e
import Theorems.hex_7c.hex_02.Thm_GlobalTheory_Vert_chiLenPic_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_20.hex_7b.Thm_P2M_GlobalTheory_Vert_FiniteLenTwists_of_shortExact__44f255135406
import Theorems.hex_d5.hex_9c.Thm_GlobalTheory_Vert_chiLenPic_shortExact
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_f9.hex_01.Thm_GlobalTheory_bwdDiff_apply
import Theorems.hex_75.hex_72.Thm_P2M_GlobalTheory_CechAcyclicMod_of_shortExact__4c4247d18efb
import Theorems.hex_a4.hex_fc.Thm_P2M_GlobalTheory_FiniteCohTwists_of_shortExact__0a08babb436d
import Theorems.hex_62.hex_28.Thm_P2M_GlobalTheory_FiniteCoh_of_shortExact__42012e889211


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
open GlobalTheory GlobalTheory.Vert
variable {X Y : Scheme.{0}} (R : Type) [CommRing R] [Algebra R Γ(X, ⊤)]
variable {F G : X.Modules} {M N : LB X} {S : ShortComplex X.Modules}
variable {R}
namespace GlobalTheory.Vert
theorem _root_.solution {L : LB X} (hL : L.IsLB) (s : L.Sec) [Mono (cutHom F hL s)]
    (h : FiniteLenTwists R F) : FiniteLenTwists R (cut F hL s) ∧
      bwdDiff (cls L hL) (chiLenPic R F) = chiLenPic R (cut F hL s) := by
  have h₁ := h.twist (isLB_lbZPow hL (-1))
  have h₃ := h₁.of_shortExact₃ (shortExact_cutComplex F hL s) h
  refine ⟨h₃, funext fun c => ?_⟩
  have e := congrFun (chiLenPic_shortExact (shortExact_cutComplex F hL s) h₁ h₃) c
  change chiLenPic R F c =
    chiLenPic R (twist F (lbZPow L (-1))) c + chiLenPic R (cut F hL s) c at e
  rw [chiLenPic_twist R F (isLB_lbZPow hL (-1)), cls_lbZPow hL, neg_one_zsmul,
    neg_add_eq_sub] at e
  rw [bwdDiff_apply, e, add_sub_cancel_left]
end GlobalTheory.Vert
