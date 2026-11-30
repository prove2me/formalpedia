-- Prove2me | solution 1 for UpperTheory.V.ZK.hbd_hmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:56:56.217251+00:00
-- url     : https://prove2.me/submissions/c4d75a35-5299-4b7d-bf04-eb130e7090c8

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
theorem _root_.solution {H : Type} (f : G → H) (n : ℕ) (y : Ch A G (n + 1)) :
    hbd A H n (hmap A f (n + 1) y) = hmap A f n (hbd A G n y) := by
  refine ch_ext A (f := (hbd A H n).comp (hmap A f (n + 1))) (g := (hmap A f n).comp (hbd A G n)) (fun x => ?_) y
  simp only [LinearMap.comp_apply, hmap_single, hbd_single, one_smul, map_sum, map_smul]
end UpperTheory.V.ZK
