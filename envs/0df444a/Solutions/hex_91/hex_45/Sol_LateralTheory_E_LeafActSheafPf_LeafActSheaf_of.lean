-- Prove2me | solution 1 for LateralTheory.E.LeafActSheafPf.LeafActSheaf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:18:00.347538+00:00
-- url     : https://prove2.me/submissions/2e704912-fb4e-46bd-bd56-1f56853eb923

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
import Theorems.hex_d4.hex_89.Thm_LateralTheory_E_LeafActSheafPf_act_add_left
import Theorems.hex_c8.hex_ce.Thm_LateralTheory_E_LeafActSheafPf_act_smul_left
import Theorems.hex_5e.hex_8d.Thm_LateralTheory_E_LeafActSheafPf_act_add_right
import Theorems.hex_5c.hex_30.Thm_LateralTheory_E_LeafActSheafPf_act_smul_right
import Theorems.hex_c8.hex_a9.Thm_LateralTheory_E_LeafActSheafPf_act_res
import Theorems.hex_1c.hex_15.Thm_LateralTheory_E_LeafActSheafPf_act_map
import Theorems.hex_b5.hex_ed.Thm_LateralTheory_E_LeafActSheafPf_act_gen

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
theorem _root_.solution : LeafActSheaf := by
  intro q _
  refine ⟨fun F U => LinearMap.mk₂ (ULift.{1} (ZMod q)) (fun a b => act F a b)
    (act_add_left F) (act_smul_left F) (act_add_right F) (act_smul_right F), ?_, ?_, ?_⟩
  · intro F V U g a b
    exact act_res F g a b
  · intro F G φ U a b
    exact act_map φ a b
  · intro F U ζ b
    exact act_gen F ζ b
end LateralTheory.E.LeafActSheafPf
