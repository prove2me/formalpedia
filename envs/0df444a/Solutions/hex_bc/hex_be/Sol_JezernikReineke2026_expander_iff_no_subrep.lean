-- Prove2me | solution 1 for JezernikReineke2026.expander_iff_no_subrep
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:50:39.259407+00:00
-- url     : https://prove2.me/submissions/cd17e771-4e2b-4f9f-adb3-910cd3af5e66

import Definitions.hex_9c.hex_c8.Def_JezernikReineke2026_Defs
import Mathlib

open JezernikReineke2026
open Module Filter Topology

theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n k : ℕ} (T : Fin k → Matrix (Fin n) (Fin n) F) (ε : ℝ) :
    IsExpander F T ε ↔ ∀ U W : Submodule F (Fin n → F), IsSubrep F T U W → 2 * finrank F U ≤ n →
      (1 + ε) * (finrank F U : ℝ) ≤ (finrank F W : ℝ) := by
  constructor
  · intro h U W hUW hU
    -- `expandSpan T U` is the least `W` such that `(U, W)` is a subrepresentation.
    have hle : expandSpan F T U ≤ W := by
      unfold expandSpan
      exact sup_le hUW.1 (iSup_le hUW.2)
    have hfr : finrank F (expandSpan F T U) ≤ finrank F W := Submodule.finrank_mono hle
    have hfr' : (finrank F (expandSpan F T U) : ℝ) ≤ (finrank F W : ℝ) := by exact_mod_cast hfr
    exact le_trans (h U hU) hfr'
  · intro h U hU
    refine h U (expandSpan F T U) ⟨?_, ?_⟩ hU
    · unfold expandSpan
      exact le_sup_left
    · intro i
      unfold expandSpan
      exact le_sup_of_le_right (le_iSup (fun i => U.map (Matrix.toLin' (T i))) i)
