-- Prove2me | solution 1 for P2M_BaseChangeColon_Corr_key__c6d596aef223
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:26:29.32166+00:00
-- url     : https://prove2.me/submissions/1470e675-4868-413d-924f-4b342e48d9dc

import Mathlib
import Definitions.hex_df.hex_f1.Def_Development_WeilBound_CoreStatements_IdealCycleValues_LengthLocQuot
import Theorems.hex_13.hex_8e.Thm_BaseChangeColon_Corr_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.Corr
variable {R R' : Type*} [CommRing R] [CommRing R'] {φ : R →+* R'} {P' : Ideal R'} {s : R}
namespace BaseChangeColon.Corr
theorem _root_.solution (h : ∀ r : R', ∃ (n : ℕ) (g : R), φ s ^ n * r - φ g ∈ P') (J : Ideal R) (hJ : P'.comap φ ≤ J)
    {t : R} (ht : φ t ∈ P' ⊔ J.map φ) : ∃ n : ℕ, s ^ n * t ∈ J := by
  obtain ⟨n, g, hg, hn⟩ := key h J hJ ht
  refine ⟨n, ?_⟩
  have h1 : s ^ n * t - g ∈ J := hJ (by
    rw [Ideal.mem_comap, map_sub, map_mul, map_pow]
    exact hn)
  simpa using J.add_mem h1 hg
end BaseChangeColon.Corr
