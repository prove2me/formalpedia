-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.uniform_selectors_win_every_presentation_at_positive_budgets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:56:19.552439+00:00
-- url     : https://prove2.me/submissions/9f41b9b7-1c88-4105-a5f0-5274b56ba3c4

import Theorems.hex_82.hex_40.Thm_StudentTeacher976_Adaptivity_uniform_selector_games_iff_effective_budgets_positive
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (S : Word→Word) (hS : InFP i S) (hcorrect : ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hrpos : ∀ n,1≤resource r n) (hqpos : ∀ n,1≤resource q n) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P r q g ∧ StudentWins P r q g := by
  exact (uniform_selector_games_iff_effective_budgets_positive i P S hS hcorrect r q hr hq).mpr
    (fun n => ⟨hrpos n,hqpos n⟩)
