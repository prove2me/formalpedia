-- Prove2me | solution 1 for UpperTheory.V.ZK.hprism_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:14.068974+00:00
-- url     : https://prove2.me/submissions/f0e54392-8013-491a-abe4-cb1bb8f3be4a

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
import Theorems.hex_a5.hex_28.Thm_UpperTheory_V_ZK_ch_ext
import Theorems.hex_6e.hex_72.Thm_UpperTheory_V_ZK_hprism_single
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
theorem _root_.solution (f : G → G) (y : Ch A G 0) : hprism A f 0 y = 0 := by
  refine ch_ext A (f := hprism A f 0) (g := 0) (fun x => ?_) y
  simp [hprism_single]
end UpperTheory.V.ZK
