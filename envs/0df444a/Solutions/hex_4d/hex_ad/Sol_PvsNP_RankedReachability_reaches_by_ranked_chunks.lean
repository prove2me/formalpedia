-- Prove2me | solution 1 for PvsNP.RankedReachability.reaches_by_ranked_chunks
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T05:29:04.034848+00:00
-- url     : https://prove2.me/submissions/9f9223f0-dc75-40da-a96e-bd636c728a8a

import Mathlib

set_option autoImplicit false



theorem solution {S : Type*} (step : S → S) (emits : S → Prop)
    (invariant : S → Prop) (rank : S → ℕ) (start : S) (T : ℕ)
    (initial : invariant start) (budget : rank start ≤ T)
    (progress : ∀ s, invariant s →
      ∃ d : ℕ, 0 < d ∧ d ≤ rank s ∧
        ((∃ t < d, emits ((step^[t]) s)) ∨
         (invariant ((step^[d]) s) ∧ d + rank ((step^[d]) s) ≤ rank s))) :
    ∃ t < T, emits ((step^[t]) start) := by
  have bounded (b : ℕ) : ∀ s : S, invariant s → rank s ≤ b →
      ∃ t < b, emits ((step^[t]) s) := by
    induction b using Nat.strong_induction_on with
    | h b smaller =>
      intro s accepted enough
      obtain ⟨d, dPos, paid, terminal | continues⟩ := progress s accepted
      · obtain ⟨t, inside, tick⟩ := terminal
        exact ⟨t, by omega, tick⟩
      · obtain ⟨acceptedNext, rankNext⟩ := continues
        obtain ⟨t, inside, tick⟩ := smaller (b - d) (by omega)
          ((step^[d]) s) acceptedNext (by omega)
        exact ⟨t+d, by omega, by rwa [Function.iterate_add_apply]⟩
  exact bounded T start initial budget

#print axioms solution
