-- Prove2me | solution 1 for Cycbp.orientQ
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:54:49.383022+00:00
-- url     : https://prove2.me/submissions/394741d6-bb31-45ef-98fb-2da6e57f1ffd

import Definitions.hex_01.hex_09.Def_Cycbp_Extract

open Cycbp
open SimpleGraph
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
universe u
variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- The longer side of `Q` at the vertex `q iw`: `qq 0 = q iw`, length `L ≥ (k-1)/2`. -/
theorem solution {q : ℕ → V} {a b : V} (hQ : IsPathFn G k q a b) {iw : ℕ} (hiw : iw < k) :
    ∃ (qq : ℕ → V) (L : ℕ), qq 0 = q iw ∧ k ≤ 2 * L + 1 ∧ L + 1 ≤ k ∧
      (∀ s, s < L → G.Adj (qq s) (qq (s + 1))) ∧
      (∀ s₁ s₂, s₁ ≤ L → s₂ ≤ L → qq s₁ = qq s₂ → s₁ = s₂) ∧
      (∀ s, s ≤ L → ∃ i, i < k ∧ qq s = q i) := by
  by_cases h : 2 * iw + 1 ≤ k
  · refine ⟨fun s => q (iw + s), k - 1 - iw, by simp, by omega, by omega, fun s hs => ?_,
      fun s₁ s₂ h₁ h₂ e => ?_, fun s hs => ⟨iw + s, by omega, rfl⟩⟩
    · have := hQ.adj (iw + s) (by omega); rwa [show iw + s + 1 = iw + (s + 1) by omega] at this
    · have := hQ.inj _ _ (by omega) (by omega) e; omega
  · refine ⟨fun s => q (iw - s), iw, by simp, by omega, by omega, fun s hs => ?_,
      fun s₁ s₂ h₁ h₂ e => ?_, fun s hs => ⟨iw - s, by omega, rfl⟩⟩
    · have := hQ.adj (iw - s - 1) (by omega)
      rw [show iw - s - 1 + 1 = iw - s by omega] at this
      simp only [show iw - (s + 1) = iw - s - 1 by omega]
      exact this.symm
    · have := hQ.inj _ _ (by omega) (by omega) e; omega
