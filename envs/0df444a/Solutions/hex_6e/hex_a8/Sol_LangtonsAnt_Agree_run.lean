-- Prove2me | solution 1 for LangtonsAnt.Agree.run
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:22.314265+00:00
-- url     : https://prove2.me/submissions/0259ab1b-685e-4a10-a6d4-9f453e1db61d

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma

/-
The Highway Lemma: if, inside a region `R` with `R + v ⊆ R`, the world after
one period is the old world shifted by `v`, and the ant did not leave `R`
during that period, then the ant's motion is periodic with drift `v` forever.
-/

namespace LangtonsAnt

/-! ### Cell arithmetic -/

/-! ### Translation covariance -/

/-! ### Locality -/

/-- A step only looks at the cell under the ant: agreement on `R` survives a step
taken from inside `R`. -/
theorem Agree.step {R : Cell → Prop} {s t : State} (h : Agree R s t) (hp : R s.pos) :
    Agree R (step s) (step t) := by
  have hc : s.col s.pos = t.col t.pos := by rw [← h.pos]; exact h.col _ hp
  have ht : turn s = turn t := by simp [turn, hc, h.dir]
  refine ⟨?_, ?_, ?_⟩
  · simp only [LangtonsAnt.step, ht, h.pos]
  · simp only [LangtonsAnt.step, ht]
  · intro z hz
    simp only [LangtonsAnt.step, ← h.pos]
    by_cases hzp : z = s.pos
    · simp [hzp, h.col _ hp]
    · simp [hzp, h.col z hz]

/-! ### The induction -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {R : Cell → Prop} (n : Nat) {s t : State} (h : Agree R s t)
    (hp : ∀ j, j < n → R (run j s).pos) : Agree R (run n s) (run n t) := by
  induction n generalizing s t with
  | zero => exact h
  | succ n ih =>
    rw [run_succ, run_succ]
    apply ih (h.step (hp 0 (by omega)))
    intro j hj
    have := hp (j + 1) (by omega)
    rwa [run_succ] at this
