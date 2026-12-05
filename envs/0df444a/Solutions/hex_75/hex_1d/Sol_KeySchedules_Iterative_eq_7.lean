-- Prove2me | solution 1 for KeySchedules.Iterative.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:32:32.469027+00:00
-- url     : https://prove2.me/submissions/ab8d629a-1927-4b1a-8fcf-c1c3fd91055a

import Mathlib
import Definitions.hex_a1.hex_74.Def_KeySchedules_Iterative_Oracles
import Definitions.hex_07.hex_7e.Def_KeySchedules_Iterative_KeyedGames

open KeySchedules.Iterative

theorem solution {I : Interface} {K K' : Type} [Fintype K] [Nonempty K] [Fintype K']
    [Nonempty K'] (E : KeyedGame I K) (H : K' → K) (q : ℕ)
    (bad : Set (Transcript I × K)) (g : Transcript I × K → ℝ) (hcert : E.IsExpCert q bad g)
    (τ : Transcript I) (hτ : WithinQueries τ q) (k' : K')
    (hpos : 0 < (E.comp H).idealAux τ k') :
    (E.comp H).realAux τ k' / (E.comp H).idealAux τ k'
        = E.realAux τ (H k') / E.idealAux τ (H k') ∧
    E.realAux τ (H k') / E.idealAux τ (H k') ≥ 1 - gStar bad g (τ, H k') := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hK' : (0 : ℝ) < Fintype.card K' := by exact_mod_cast Fintype.card_pos
  have hI : 0 < E.ideal.prob τ := by
    simp only [KeyedGame.idealAux, KeyedGame.comp] at hpos
    exact pos_of_mul_pos_right hpos (inv_nonneg.mpr hK'.le)
  have hIK : 0 < E.idealAux τ (H k') := by
    simp only [KeyedGame.idealAux]; positivity
  refine ⟨?_, ?_⟩
  · simp only [KeyedGame.realAux, KeyedGame.idealAux, KeyedGame.comp]
    rw [mul_div_mul_left _ _ (inv_ne_zero hK'.ne'), mul_div_mul_left _ _ (inv_ne_zero hK.ne')]
  · obtain ⟨hg0, hratio⟩ := hcert τ (H k') hτ hIK
    rw [ge_iff_le, le_div_iff₀ hIK]
    unfold gStar
    have hR : 0 ≤ E.realAux τ (H k') :=
      mul_nonneg (inv_nonneg.mpr hK.le) ((E.real (H k')).prob_nonneg τ)
    split_ifs with hb
    · simpa using hR
    · rcases le_total 1 (g (τ, H k')) with h1 | h1
      · simpa [min_eq_left h1] using hR
      · simpa [min_eq_right h1] using hratio hb
