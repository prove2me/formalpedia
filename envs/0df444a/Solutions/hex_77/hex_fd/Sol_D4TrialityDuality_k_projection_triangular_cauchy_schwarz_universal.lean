-- Prove2me | solution 1 for D4TrialityDuality.k_projection_triangular_cauchy_schwarz_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:16:26.293993+00:00
-- url     : https://prove2.me/submissions/71a09407-dba3-4864-974d-55408d263623

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N
import Theorems.hex_19.hex_b3.Thm_D4TrialityDuality_k_projection_rev_universal
import Theorems.hex_05.hex_08.Thm_D4TrialityDuality_sumPrefixSq_eq_rev
import Theorems.hex_e7.hex_7a.Thm_D4TrialityDuality_sumSq_reverse_eq

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution (us : List Nat) :
    2 * sumPrefixSq us ≤ us.length * (us.length + 1) * sumSq us := by
  have h := k_projection_rev_universal us.reverse
  have hrev : us.reverse.reverse = us := List.reverse_reverse us
  have hp := sumPrefixSq_eq_rev us.reverse
  rw [hrev] at hp
  rw [hp, ← sumSq_reverse_eq us]
  simpa only [List.length_reverse] using h
