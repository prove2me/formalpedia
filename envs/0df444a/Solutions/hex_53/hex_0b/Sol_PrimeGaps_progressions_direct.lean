-- Prove2me | solution 1 for PrimeGaps.progressions_direct
-- status  : ACCEPTED   (prove)
-- author  : @adnan.ahmad
-- created : 2026-12-19T00:52:49.596542+00:00
-- url     : https://prove2.me/submissions/eb8dc00c-03a9-4ee4-bda7-d66629a92fbe

import Definitions.hex_22.hex_4a.Def_AhmadPrecedingGapBasics
import Theorems.hex_66.hex_46.Thm_PrimeGaps_multiple_progression

set_option autoImplicit false
section
/-! Public entry point. All cited results from analytic number theory enter
as explicit hypotheses in theorem statements. -/
namespace PrimeGaps



/-- The arithmetic progression conclusion via the stronger multiples result. -/
theorem progressions_direct (sieve : DHL 50) (k : ℕ) :
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∀ i < k, 6 ∣ a+i*d ∧ PreGap (a+i*d) := by
  obtain ⟨D,hD,h6,hg⟩ := multiple_progression sieve k
  refine ⟨D,D,hD,hD,?_⟩
  intro i hi
  rw [show D+i*D=(i+1)*D by ring]
  exact ⟨dvd_mul_of_dvd_right h6 _,hg (i+1) (by omega) (by omega)⟩



end PrimeGaps

namespace PrimeGaps





end PrimeGaps
end

theorem solution : PrimeGaps.DHL 50 → ∀ (k : ℕ), ∃ a d, 0 < a ∧ 0 < d ∧ ∀ i < k, 6 ∣ a + i * d ∧ PrimeGaps.PreGap (a + i * d) := @PrimeGaps.progressions_direct
