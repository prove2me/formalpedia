-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.act_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:13:28.453136+00:00
-- url     : https://prove2.me/submissions/97398bd5-830b-40ed-92c2-714baf3fd71a

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
import Theorems.hex_0f.hex_82.Thm_LateralTheory_E_LeafActSheafPf_good_unique
import Theorems.hex_12.hex_8e.Thm_LateralTheory_E_LeafActSheafPf_act_good
import Theorems.hex_0c.hex_43.Thm_LateralTheory_E_LeafUnitActPfAug_aug_map
import Theorems.hex_01.hex_b2.Thm_LateralTheory_E_LeafUnitActPfAug_aug_mk_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {q : ℕ}
namespace LateralTheory.E.LeafActSheafPf
theorem _root_.solution (F : Shv (ZMod q)) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) (b : Sec F U) : act F (twGen 0 ζ) b = b := by
  refine good_unique F _ b _ _ (act_good F _ b) (fun V g x hx => ?_)
  let y : (twF q 0).obj Γ(U, ⊤) := Submodule.Quotient.mk (Finsupp.single ζ 1)
  have e : aug q Γ(V, ⊤) (((twF q 0).map g.appTop).hom y) = 1 := (aug_map q g.appTop y).trans (aug_mk_single q ζ)
  have hs : ofRings.sec (twF q 0) V (((twF q 0).map g.appTop).hom y) = ofRings.sec (twF q 0) V x := by
    rw [← hx]; exact (etaleTwistZero_sheafifiedSection_of_ring_restrict g y).symm
  exact (one_smul _ _).symm.trans ((congrArg (· • Sec.res g b) e).symm.trans (aug_smul_eq F _ x hs _))
end LateralTheory.E.LeafActSheafPf
