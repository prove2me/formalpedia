-- Prove2me | solution 3 for DeciSigma1.decideDisjEntailsTopFreeFin_correct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:49.989728+00:00
-- url     : https://prove2.me/submissions/17d5a96b-bf06-4865-a3ac-e99b60c9af64

module
public import Definitions.hex_4f.hex_8a.Def_LeanPool_DeciSigma1_Encodings
public import Definitions.hex_44.hex_7c.Def_LeanPool_DeciSigma1_Holes_Fresh_ElementaryBound
public import Definitions.hex_42.hex_15.Def_LeanPool_DeciSigma1_Holes_Tail_ClosedForm
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_96.hex_0e.Def_LeanPool_DeciSigma1_Main
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1
variable {n : ℕ} {V : Type}
variable [Fintype V] [DecidableEq V] {k : ℕ}
theorem solution (Γ : List (Constraints.TopFree.Lit n V))
    (q : Fin k → V × V) :
    @decide _ (decideDisjEntailsTopFreeFin Γ q) = true ↔ DisjEntailsTopFreeFin Γ q := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold decide; try unfold decideDisjEntailsTopFreeFin; try unfold true; first | tauto | simp_all | grind | aesop)
