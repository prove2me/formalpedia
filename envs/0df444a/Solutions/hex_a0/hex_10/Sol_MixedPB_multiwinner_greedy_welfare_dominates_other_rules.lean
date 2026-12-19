-- Prove2me | solution 1 for MixedPB.multiwinner_greedy_welfare_dominates_other_rules
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:50:52.185099+00:00
-- url     : https://prove2.me/submissions/bc88b8a1-8efa-4a68-954c-d4bf9db2cdf0

import Theorems.hex_4d.hex_e2.Thm_MixedPB_multiwinner_greedy_efficient
import Theorems.hex_f3.hex_2e.Thm_MixedPB_seq_phragmen_run_properties
import Theorems.hex_c9.hex_fb.Thm_MixedPB_bos_run_properties
import Theorems.hex_af.hex_9f.Thm_MixedPB_greedy_cc_outcome_feasible_exhaustive_or_covering
import Theorems.hex_d4.hex_fb.Thm_MixedPB_value_greedy_run_properties

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v : GreedyVariant) (B : ℝ) (hB : 0 ≤ B)
    (T : Finset P) (hT : GreedyRun I B v ∅ T) :
    (∀ (ℓ ℓf : Fin n → ℝ) T', SeqPhragmenRun I B ℓ ∅ ℓf T' → welfare I T' ≤ welfare I T) ∧
    (∀ (b bf : Fin n → ℝ) T', (∀ i, 0 ≤ b i) → BOSRun I B b ∅ bf T' →
      welfare I T' ≤ welfare I T) ∧
    (∀ T', GreedyCCRun I B ∅ T' → welfare I T' ≤ welfare I T) ∧
    (∀ (μ : P → ℝ) T', ValueGreedyRun I μ B ∅ T' → welfare I T' ≤ welfare I T) := by
  have h0 : costSet I ∅ ≤ B := by simpa [costSet] using hB
  have key := multiwinner_greedy_efficient I hI v B T hT
  refine ⟨fun ℓ ℓf T' h => key T' ((seq_phragmen_run_properties I B ℓ ℓf ∅ T' h).2.1 h0),
    fun b bf T' hb h => key T' ((bos_run_properties I B b bf ∅ T' h hb).2.1 h0),
    fun T' h => key T' ((greedy_cc_outcome_feasible_exhaustive_or_covering I B ∅ T' h).2.1 h0),
    fun μ T' h => key T' ((value_greedy_run_properties I μ B ∅ T' h).2.1 h0)⟩
