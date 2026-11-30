-- Prove2me | solution 1 for GlobalTheory.Harm.partOf_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:36:47.470331+00:00
-- url     : https://prove2.me/submissions/1201c4ef-3649-4158-a739-2b5a792560f5

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution {m : ℕ} (c : Fin m → ℕ) : Antitone (partOf c) := fun _ _ h =>
  Finset.sum_le_sum_of_subset (Finset.Ici_subset_Ici.mpr h)
end GlobalTheory.Harm
