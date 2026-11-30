-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.act_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:13:32.933461+00:00
-- url     : https://prove2.me/submissions/1b8d204b-1e51-4fed-a37f-7d0cdf1bcba8

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
import Theorems.hex_0f.hex_82.Thm_LateralTheory_E_LeafActSheafPf_good_unique
import Theorems.hex_12.hex_8e.Thm_LateralTheory_E_LeafActSheafPf_act_good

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
theorem _root_.solution (F : Shv (ZMod q)) {U : Scheme.{0}} (c : ULift.{1} (ZMod q)) (a : Sec (tw q 0) U) (b : Sec F U) :
    act F a (c • b) = c • act F a b := by
  refine good_unique F a _ _ _ (act_good F a _) (fun V g x hx => ?_)
  rw [res_smul, res_smul, act_good F a b V g x hx, smul_comm]
end LateralTheory.E.LeafActSheafPf
