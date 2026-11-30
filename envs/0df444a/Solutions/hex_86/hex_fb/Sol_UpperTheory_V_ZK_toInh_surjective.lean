-- Prove2me | solution 1 for UpperTheory.V.ZK.toInh_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:20:07.995139+00:00
-- url     : https://prove2.me/submissions/800c88b0-9891-42cc-9f60-381b269d2893

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
import Theorems.hex_74.hex_32.Thm_UpperTheory_V_ZK_toInh_partialProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
variable [Group G]
namespace UpperTheory.V.ZK
theorem _root_.solution (n : ℕ) : Function.Surjective (toInh A G n) := fun z => by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩
  | single g c => exact ⟨_, toInh_partialProd A n g c⟩
end UpperTheory.V.ZK
