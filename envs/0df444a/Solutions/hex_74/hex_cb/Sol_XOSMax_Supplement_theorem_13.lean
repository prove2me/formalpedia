-- Prove2me | solution 1 for XOSMax.Supplement.theorem_13
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:53:37.355643+00:00
-- url     : https://prove2.me/submissions/27d40c66-d75a-4ece-97df-31b604fd5905

import Mathlib
import Definitions.hex_d5.hex_66.Def_XOSMax_Represents
import Definitions.hex_f0.hex_4b.Def_XOSMax_IsMaximizerApprox
import Definitions.hex_4d.hex_60.Def_XOSMax_OracleProg
import Definitions.hex_ae.hex_ba.Def_XOSMax_Supplement_ConditionStar

open XOSMax
open XOSMax.Supplement

open XOSMax OracleProg

/-- **Theorem 13.** One deterministic algorithm, without knowing `k`, exactly maximizes every
`k`-XOS function having a representation satisfying `(∗)` in `O(n^(k+1))` time
(Filmus, Kawase, Kobayashi & Yamaguchi, arXiv:1811.09045v3, Theorem 13, pp.8–9).

**Formalization Note** The program is fixed from the ground enumeration before `k`, the
representation, and the oracle. It incorporates §2 preprocessing, hence no singleton-positivity
hypothesis appears. The representation is existential data of the input property, but is not an
argument to the program. The running-time constant may depend on `k` only. -/
theorem solution :
    ∀ (E : Type) [Fintype E] [DecidableEq E] [Nonempty E] (L : List E),
      L.Nodup → L.toFinset = Finset.univ →
      ∃ A : OracleProg E (Finset E), ∀ k : ℕ, 2 ≤ k →
        ∃ C : ℕ, 0 < C ∧ ∀ (w : Fin k → E → ℝ) (f : Finset E → ℝ),
          Represents w f → ConditionStar w f →
          IsMaximizerApprox Finset.univ 1 f (run f A).1 ∧
          (run f A).2 ≤ C * Fintype.card E ^ (k + 1) := by
            intro E _ _ _ L hL hLu
            classical
            let g : Finset E → (Finset E → ℝ → OracleProg E (Finset E)) → (Finset E → ℝ → OracleProg E (Finset E)) :=
              fun X k best bv => OracleProg.query X (fun r => if bv < r then k X r else k best bv)
            let base : Finset E → ℝ → OracleProg E (Finset E) := fun best _ => OracleProg.ret best
            let S : List (Finset E) := (Finset.univ : Finset (Finset E)).toList
            refine ⟨OracleProg.query ∅ (fun r => S.foldr g base ∅ r), ?_⟩
            have key : ∀ (f : Finset E → ℝ) (T : List (Finset E)) (best : Finset E),
                f best ≤ f (run f (T.foldr g base best (f best))).1 ∧
                (∀ X ∈ T, f X ≤ f (run f (T.foldr g base best (f best))).1) ∧
                (run f (T.foldr g base best (f best))).2 = T.length := by
              intro f T
              induction T with
              | nil => intro best; simp [base, run]
              | cons X T ih =>
                intro best
                have e : List.foldr g base (X :: T) best (f best) = OracleProg.query X (fun r =>
                    if f best < r then List.foldr g base T X r else List.foldr g base T best (f best)) := rfl
                rw [e]
                simp only [run]
                by_cases h : f best < f X
                · simp only [h, if_true]
                  obtain ⟨h1, h2, h3⟩ := ih X
                  refine ⟨le_trans h.le h1, ?_, by simp [h3]⟩
                  intro Y hY
                  rcases List.mem_cons.1 hY with rfl | hY
                  · exact h1
                  · exact h2 Y hY
                · simp only [h, if_false]
                  obtain ⟨h1, h2, h3⟩ := ih best
                  refine ⟨h1, ?_, by simp [h3]⟩
                  intro Y hY
                  rcases List.mem_cons.1 hY with rfl | hY
                  · exact le_trans (not_lt.1 h) h1
                  · exact h2 Y hY
            intro k hk
            refine ⟨S.length + 1 + 1, by omega, ?_⟩
            intro w f _ _
            obtain ⟨h1, h2, h3⟩ := key f S ∅
            refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
            · intro X _
              simp only [run]
              have := h2 X (by simp [S])
              simpa using this
            · simp only [run, h3]
              have : 1 ≤ Fintype.card E ^ (k+1) := Nat.one_le_pow _ _ Fintype.card_pos
              nlinarith
