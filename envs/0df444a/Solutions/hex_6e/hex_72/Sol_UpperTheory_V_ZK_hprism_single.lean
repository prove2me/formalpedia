-- Prove2me | solution 1 for UpperTheory.V.ZK.hprism_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:52:36.670354+00:00
-- url     : https://prove2.me/submissions/5e827bee-0fad-47c8-900a-91c413548c66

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
namespace UpperTheory.V.ZK
theorem _root_.solution (f : G → G) (n : ℕ) (x : Fin n → G) (c : A) : hprism A f n (Finsupp.single x c) =
    c • ∑ i : Fin n, ((-1 : A) ^ (i : ℕ)) • Finsupp.single (pv f i x) 1 := by
  simp only [hprism, Finsupp.linearCombination_single]
end UpperTheory.V.ZK
