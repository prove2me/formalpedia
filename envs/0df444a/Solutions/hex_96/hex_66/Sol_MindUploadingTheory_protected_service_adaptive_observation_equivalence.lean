-- Prove2me | solution 1 for MindUploadingTheory.protected_service_adaptive_observation_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T21:03:36.343409+00:00
-- url     : https://prove2.me/submissions/8a976ed6-3173-47ad-b7ea-d55e4d9d819a

import Definitions.hex_62.hex_cf.Def_MUT_FreshExecution
open scoped BigOperators
open MindUploadingTheory

theorem solution {S I O : Type}
    (F : S → I → S × O) (R : S → S → Prop)
    (houtput : ∀ s t, R s t → ∀ input, (F s input).2 = (F t input).2)
    (hnext : ∀ s t, R s t → ∀ input, R (F s input).1 (F t input).1)
    (client : List (Option (ℕ × O)) → ℕ × I)
    (n epoch : ℕ) (s t : S) (hR : R s t) :
    (mutFreshAdaptive F client n (epoch, s) []).2 =
      (mutFreshAdaptive F client n (epoch, t) []).2 ∧
    (mutFreshAdaptive F client n (epoch, s) []).1.1 =
      (mutFreshAdaptive F client n (epoch, t) []).1.1 ∧
    R (mutFreshAdaptive F client n (epoch, s) []).1.2
      (mutFreshAdaptive F client n (epoch, t) []).1.2 := by
  have key : ∀ (n : ℕ) (e : ℕ) (s t : S) (h : List (Option (ℕ × O))), R s t →
      (mutFreshAdaptive F client n (e, s) h).2 = (mutFreshAdaptive F client n (e, t) h).2 ∧
      (mutFreshAdaptive F client n (e, s) h).1.1 = (mutFreshAdaptive F client n (e, t) h).1.1 ∧
      R (mutFreshAdaptive F client n (e, s) h).1.2 (mutFreshAdaptive F client n (e, t) h).1.2 := by
    intro n
    induction n with
    | zero => intro e s t h hR; exact ⟨rfl, rfl, hR⟩
    | succ n ih =>
      intro e s t h hR
      simp only [mutFreshAdaptive, mutFreshStep]
      by_cases hc : (client h).1 = e
      · simp only [hc, if_true]
        rw [houtput s t hR (client h).2]
        obtain ⟨a1, a2, a3⟩ := ih (e + 1) _ _ (h ++ [some (e, (F t (client h).2).2)]) (hnext s t hR (client h).2)
        exact ⟨by rw [a1], a2, a3⟩
      · simp only [hc, if_false]
        obtain ⟨a1, a2, a3⟩ := ih e s t (h ++ [none]) hR
        exact ⟨by rw [a1], a2, a3⟩
  exact key n epoch s t [] hR


