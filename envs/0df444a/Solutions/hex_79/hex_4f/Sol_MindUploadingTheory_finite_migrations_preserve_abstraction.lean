-- Prove2me | solution 1 for MindUploadingTheory.finite_migrations_preserve_abstraction
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:40:00.205221+00:00
-- url     : https://prove2.me/submissions/f9abdad1-e80d-49bf-99c0-7d4ae2fe4518

import Definitions.hex_a6.hex_b3.Def_MUT_VersionedExecution

open MindUploadingTheory

theorem solution
    {X : ℕ → Type} {Z U : Type}
    (migrate : (i : ℕ) → X i → X (i + 1))
    (update : (i : ℕ) → X i → U → X i)
    (α : (i : ℕ) → X i → Z)
    (hmigrate : ∀ i x, α (i + 1) (migrate i x) = α i x)
    (start : Sigma X) (n : ℕ) :
    let finish :=
      (List.replicate n (none : Option U)).foldl (versionedStep migrate update) start
    α finish.1 finish.2 = α start.1 start.2 := by
  dsimp only
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    exact hmigrate start.1 start.2
