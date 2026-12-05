-- Prove2me | solution 1 for GlobalTheory.TypeSumCtrl.mem_allWords
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:55.891768+00:00
-- url     : https://prove2.me/submissions/2bbc603d-7d3f-4674-96b3-842ad83a6dfe

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Definitions.hex_8e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
noncomputable section
open GlobalTheory GlobalTheory.TypeSumCtrl

theorem solution {α : Type} {k : ℕ} (E : Fin k → α) :
    ∀ (m : ℕ) (l : List α), l ∈ allWords E m ↔ l.length ≤ m ∧ ∀ X ∈ l, ∃ i, E i = X := by
  have zeroWords : allWords E 0 = [[]] := rfl
  have succWords (m : ℕ) : allWords E (m + 1) = [] :: (allWords E m).flatMap
      (fun l => (List.ofFn E).map (fun X => X :: l)) := rfl
  intro m
  induction m with
  | zero =>
    intro l
    cases l <;> simp [zeroWords]
  | succ m ih =>
    intro l
    cases l with
    | nil => simp [succWords]
    | cons X l =>
      simp only [succWords, List.mem_cons, List.mem_flatMap, List.mem_map, List.mem_ofFn,
        List.length_cons, reduceCtorEq, false_or, List.cons.injEq, forall_eq_or_imp,
        Nat.add_le_add_iff_right]
      constructor
      · rintro ⟨l', h1, Y, h2, rfl, rfl⟩
        exact ⟨((ih _).1 h1).1, h2, ((ih _).1 h1).2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨l, (ih _).2 ⟨h1, h3⟩, X, h2, rfl, rfl⟩
