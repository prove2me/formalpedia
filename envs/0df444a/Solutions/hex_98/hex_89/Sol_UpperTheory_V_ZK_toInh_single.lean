-- Prove2me | solution 1 for UpperTheory.V.ZK.toInh_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:52:43.729053+00:00
-- url     : https://prove2.me/submissions/b7c91c06-2e96-46c8-8875-94ff8f0dafd5

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_b9.hex_19.Thm_UpperTheory_V_ZK_cone_single
import Theorems.hex_02.hex_02.Thm_UpperTheory_V_ZK_hmap_single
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
variable [Group G]
namespace UpperTheory.V.ZK
theorem _root_.solution (n : ℕ) (x : Fin (n + 1) → G) (c : A) :
    toInh A G n (Finsupp.single x c) = Finsupp.single (fun i => (x i.castSucc)⁻¹ * x i.succ) c := by
  simp [toInh]
end UpperTheory.V.ZK
