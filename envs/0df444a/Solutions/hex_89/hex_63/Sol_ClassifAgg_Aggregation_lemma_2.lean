-- Prove2me | solution 1 for ClassifAgg.Aggregation.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:46.039004+00:00
-- url     : https://prove2.me/submissions/343e0f46-6815-4c5a-8b74-6b2c98337c79

import Mathlib
import Definitions.hex_0a.hex_10.Def_ClassifAgg_Aggregation_Setup

open ClassifAgg.Aggregation MeasureTheory

theorem solution {d n : ℕ} (N : ℕ) (net : ℕ → Set (Set (E d))) (ρ : ℕ → ℝ)
    (Ghat : ℕ → (Fin n → E d × Bool) → Set (E d))
    (Gtil : ℕ → ℕ → (Fin n → E d × Bool) → Set (E d))
    (s : Fin n → E d × Bool)
    (hnest : ∀ j k, 1 ≤ j → j ≤ k → k ≤ N → net j ⊆ net k)
    (hERM : ∀ k, 1 ≤ k → k ≤ N →
      Ghat k s ∈ net k ∧ ∀ G ∈ net k, empRisk s (Ghat k s) ≤ empRisk s G)
    (hsel : IsPseudoSel n net ρ Ghat Gtil)
    (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) (hadm : Admissible n N net ρ Ghat j s) :
    ∀ k, j ≤ k → k ≤ N →
      (0 ≤ empRisk s (Gtil k j s) - empRisk s (Ghat j s) ∧
        empRisk s (Gtil k j s) - empRisk s (Ghat j s)
          ≤ threshold n (ρ k) (Gtil k j s) (Ghat k s) s) ∧
      |empRisk s (Gtil k j s) - empRisk s (Ghat k s)|
        ≤ threshold n (ρ k) (Gtil k j s) (Ghat k s) s := by
  intro k hjk hkN
  obtain ⟨htil, hbound⟩ := ((hsel k j s).1 ⟨hjk, hadm k hjk hkN⟩).1
  obtain ⟨hmem, hmin⟩ := hERM j hj hjN
  have hkj := (hERM k (hj.trans hjk) hkN).2 _ (hnest j k hj hjk hkN hmem)
  refine ⟨⟨sub_nonneg.mpr (hmin _ htil), ?_⟩, hbound⟩
  exact (sub_le_sub_left hkj _).trans ((le_abs_self _).trans hbound)
