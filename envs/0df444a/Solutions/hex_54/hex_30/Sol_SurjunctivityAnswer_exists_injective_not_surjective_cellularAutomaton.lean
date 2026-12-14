-- Prove2me | solution 1 for SurjunctivityAnswer.exists_injective_not_surjective_cellularAutomaton
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:28:33.360667+00:00
-- url     : https://prove2.me/submissions/c736f50d-ff33-4c60-a9df-e9c71a20b2be

import Mathlib
import Definitions.hex_b9.hex_41.Def_GottschalkSurjunctivity_Defs
import Definitions.hex_e3.hex_e9.Def_OddKaplansky
import Theorems.hex_4d.hex_62.Thm_OAI_OddKaplansky_main_theorem


theorem solution :
    ∃ (G : Type) (_ : Group G) (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (τ : (G → A) → (G → A)),
      GottschalkSurjunctivity.IsCellularAutomaton G τ ∧
        Function.Injective τ ∧ ¬ Function.Surjective τ := by
  have hm := OAI.OddKaplansky.main_theorem
  unfold OAI.OddKaplansky.MainClaim at hm
  obtain ⟨-, -, K, hKfield, hKfin, -, -, G, hG, -, -, a, b, -, -, hinj, hsurj⟩ := hm
  refine ⟨G, hG, K, hKfin, ⟨0⟩, OAI.OddKaplansky.cellular b,
    ⟨b.coeff.support, fun y => ∑ s : b.coeff.support, b.coeff s * y s, ?_⟩, hinj, hsurj⟩
  intro x g
  simp only [OAI.OddKaplansky.cellular, Finsupp.sum]
  exact (Finset.sum_coe_sort b.coeff.support (fun u => b.coeff u * x (g * u))).symm
