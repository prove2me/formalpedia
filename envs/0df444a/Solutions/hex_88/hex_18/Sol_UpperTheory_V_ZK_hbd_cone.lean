-- Prove2me | solution 1 for UpperTheory.V.ZK.hbd_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:52:32.459142+00:00
-- url     : https://prove2.me/submissions/b0b82335-ec5e-4ff1-bce8-1a9b62e1fa5b

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_32.hex_3f.Thm_UpperTheory_V_ZK_hbd_single
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.ZK.cone_single
attribute [local simp] UpperTheory.V.ZK.hmap_single

set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
namespace UpperTheory.V.ZK
theorem _root_.solution (a : G) (n : ℕ) (y : Ch A G (n + 1)) :
    hbd A G (n + 1) (cone A a (n + 1) y) = y - cone A a n (hbd A G n y) := by
  refine ch_ext A (f := (hbd A G (n + 1)).comp (cone A a (n + 1)))
    (g := LinearMap.id - (cone A a n).comp (hbd A G n)) (fun x => ?_) y
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, cone_single, hbd_single, one_smul, map_sum,
    map_smul]
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
    congr 3
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
end UpperTheory.V.ZK
