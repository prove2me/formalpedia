-- Prove2me | solution 1 for GlobalTheory.VB.cls_pull_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:55:43.335009+00:00
-- url     : https://prove2.me/submissions/c6fb9b3a-8e92-4786-b674-bf6a571d0d7d

import Mathlib
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Theorems.hex_8f.hex_c2.Thm_GlobalTheory_VB_frob_appLE
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res homOfLinear homOfLinear_app isoOfLinear toMod fun_ext_of_cover exists_fun_of_cover)
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover germ_resM)
open GlobalTheory.QCoh (IsFiniteQC appLinear appLinear_apply stalkLinear freeModule)
open GlobalTheory GlobalTheory.VB
open scoped TensorProduct
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens}
variable (p : ℕ) [Fact p.Prime]
variable (h : (p : Γ(X, ⊤)) = 0)
namespace GlobalTheory.VB
theorem _root_.solution {L : LB X} (hL : L.IsLB) (h' : (L.pull (frob X p h)).IsLB) :
    CechPic.cls _ h' = p • CechPic.cls L hL := by
  have hp := Twist.isLB_lbZPow hL p
  rw [← natCast_zsmul, ← cls_lbZPow hL p hp, CechPic.cls_eq_iff]
  have le (j : (L.pull (frob X p h)).ι) : (L.pull (frob X p h)).U j ≤ (lbZPow L p).U j :=
    (LB.pull_U_le _ j).trans (Twist.le_zpow_U (n := p) j)
  refine CechPic.iso_of_chart hp ⟨fun j => j, le, fun y i j hi hj => ?_⟩
  refine Eq.trans (congrArg _ ?_) (gm_res (𝟙 X) y (inf_le_inf (le i) (le j)) ⟨hi, hj⟩ _)
  rw [Twist.res_zpow_g _ _ _ (inf_le_inf (LB.pull_U_le _ i) (LB.pull_U_le _ j))]
  refine Units.ext ?_
  rw [← resG_self le_rfl (Units.val _), LB.resG_pull_g, zpow_natCast, Units.val_pow_eq_pow_val]
  exact frob_appLE p h _ _
end GlobalTheory.VB
