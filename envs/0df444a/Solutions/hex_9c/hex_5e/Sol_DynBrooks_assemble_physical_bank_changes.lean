-- Prove2me | solution 1 for DynBrooks.assemble_physical_bank_changes
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:55:12.97728+00:00
-- url     : https://prove2.me/submissions/1f5eb812-933e-4ca9-aefa-0cbadc248689

import Definitions.hex_47.hex_29.Def_DynBrooks_PhysicalBankChanges

open DynBrooks
open DynBrooks.PhysicalBankChanges

private theorem chunkSize (R B : ℕ) (g : Bool) (b done : ℕ) :
    (chunk R B g b done).size=(chunk R B g b 0).size := rfl

private theorem codeBound (R B : ℕ) (g : Bool) (b e done : ℕ) (hb : b<B) :
    (code R B g b e done).length ≤ span R B := by
  have upper : max (chunk R B true b 0).size (chunk R B false b 0).size ≤ span R B :=
    Finset.le_sup (f:=fun a => max (chunk R B true a 0).size (chunk R B false a 0).size) (Finset.mem_range.mpr hb)
  rw [code,(chunk R B g b done).length,chunkSize]
  cases g
  · exact (le_max_right _ _).trans upper
  · exact (le_max_left _ _).trans upper

theorem solution (R B : ℕ) (grow : Executes R B true) (erase : Executes R B false) : Nonempty (ChangingBankWrites R B) := by
  refine ⟨{
    code := code R B
    span := span R B
    w₀ := 2
    C := factor R B
    positive := by unfold factor; positivity
    bound := fun g b hb e done => codeBound R B g b e done hb
    execute := ?_ }⟩
  intro dir b hb P e done w ω s cells _ hw pc st link lane
  cases dir
  · exact erase b hb P e done w ω s cells hw pc st link lane
  · exact grow b hb P e done w ω s cells hw pc st link lane
