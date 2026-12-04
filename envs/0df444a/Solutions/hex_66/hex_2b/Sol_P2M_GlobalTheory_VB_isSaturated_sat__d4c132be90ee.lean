-- Prove2me | solution 1 for P2M_GlobalTheory_VB_isSaturated_sat__d4c132be90ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:15:21.642289+00:00
-- url     : https://prove2.me/submissions/051e5346-8b86-4e38-9087-279065c07340

import Mathlib
import Definitions.hex_33.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsQuasicoherentEigenQuot
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Theorems.hex_b4.hex_02.Thm_GlobalTheory_VB_exists_app_eq_of_epi
import Theorems.hex_d4.hex_bf.Thm_GlobalTheory_VB_isTorsionFree_of_forall_exists
import Theorems.hex_17.hex_64.Thm_P2M_GlobalTheory_VB_range_stalkLinear_sat__9f9157294ab5
import Theorems.hex_31.hex_7a.Thm_P2M_GlobalTheory_VB_germ_cokernel___eq_zero_iff_5fe33d31694a
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_6f.hex_9a.Thm_GlobalTheory_Cartier_val_res
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_f2.hex_e1.Thm_P2M_GlobalTheory_VB_Sub_cokernel___app_eq_zero_iff_d25d49db9efb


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
variable {X Y : Scheme.{0}} {F G H : X.Modules} {U V W : X.Opens} {r s : ℕ}
variable [IsIntegral X]
namespace GlobalTheory.VB
theorem _root_.solution (i : G ⟶ F) : IsSaturated (satι i) := by
  refine isTorsionFree_of_forall_exists fun V hV s hs x hx => ?_
  obtain ⟨W, h, hxW, t, ht⟩ := exists_app_eq_of_epi (cokernel.π (satι i)) s hx
  refine ⟨W, h, hxW, ht ▸ (satSub i).cokernel_π_app_eq_zero_iff.2 fun hW => ?_⟩
  rw [← range_stalkLinear_satι]
  refine (germ_cokernel_π_eq_zero_iff (satι i) hW t).1 ?_ hW
  rw [ht, germ_resM, hs]
end GlobalTheory.VB
