-- Prove2me | solution 1 for ChoresWMMS.algorithm_1_allocation_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:15:25.141714+00:00
-- url     : https://prove2.me/submissions/fb003884-3ff2-445b-9cb5-6853cc15cf41

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

open ChoresWMMS Finset in
theorem solution {n m : ℕ} (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) :
    (∀ (e : Fin m) (a : Fin n), own e = some a →
      I.v a e ≤ I.w a ∧ I.cost a (bundleAfter own e.val a) < 3 * I.w a ∧
      (∀ b ∈ activeSet I own e, I.v a e ≤ I.v b e)) ∧
    (∀ e : Fin m, own e = none → activeSet I own e = ∅) ∧
    (∀ e : Fin m, (activeSet I own e).Nonempty → ∃ a, own e = some a) := by
  refine ⟨fun e a hea => ?_, fun e he => ?_, fun e hne => ?_⟩
  · rcases hrun e with ⟨_, hnone⟩ | ⟨b, hb, hob, hmin, _⟩
    · rw [hea] at hnone; exact absurd hnone (by simp)
    · rw [hea] at hob
      cases hob
      simp only [activeSet, mem_filter, mem_univ, true_and] at hb
      exact ⟨hb.2, hb.1, hmin⟩
  · rcases hrun e with ⟨hemp, _⟩ | ⟨b, _, hob, _, _⟩
    · exact hemp
    · rw [he] at hob; exact absurd hob (by simp)
  · rcases hrun e with ⟨hemp, _⟩ | ⟨b, _, hob, _, _⟩
    · rw [hemp] at hne; simp at hne
    · exact ⟨b, hob⟩
