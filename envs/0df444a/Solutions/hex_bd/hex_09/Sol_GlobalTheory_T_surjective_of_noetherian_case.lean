-- Prove2me | solution 1 for GlobalTheory.T.surjective_of_noetherian_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:23:26.268645+00:00
-- url     : https://prove2.me/submissions/0eb66f8f-4b4a-4c71-ba46-70e911f22416

import Mathlib
import Definitions.hex_dc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCountCompactFinite
import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_11.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveOfNoetherianCase
import Theorems.hex_9f.hex_60.Thm_GlobalTheory_EtC_gmPhi_surjective_of_noetherian


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (q : ℕ) [NeZero q], (∀ (A : Type) [CommRing A] [IsNoetherianRing A], SH A → IsUnit (q : A) → ∀ i : ℤ, Function.Surjective (gmPhi q A i)) → ∀ (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ i : ℤ, Function.Surjective (gmPhi q A i) := by
  first | (exact @GlobalTheory.EtC.gmPhi_surjective_of_noetherian) | (exact GlobalTheory.EtC.gmPhi_surjective_of_noetherian) | (intros; apply GlobalTheory.EtC.gmPhi_surjective_of_noetherian  <;> assumption)
end _root_.GlobalTheory.T
