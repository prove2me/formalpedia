-- Prove2me | solution 1 for LangtonsAnt.Reached.block
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:53.639667+00:00
-- url     : https://prove2.me/submissions/631d2832-d94b-4e2e-9efe-4d81bf112905

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
import Theorems.hex_02.hex_e0.Thm_LangtonsAnt_Clear_safeStep
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_26.hex_f2.Thm_LangtonsAnt_run_stack
import Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos

/-
Lists of the cells that the ant visits, for a family with any number of stretches.

For one stretch, `proofs/langtons_ant/two_black_cells.md` has formula (4.1): three kinds of lines that describe,
for all members of a family at once, the cells on which the ant stands from a given time on. This
file does the same for a stack of stretches, with the checker of `CheckerMany.lean`.

The function `listFrom` reads what `checkL` reads, and the number `B₀` of a block. If it accepts the
guard, it returns the names of the stretches that are crossed before the block `B₀`, and a list of
*entries*. An entry stands for the cells

    cell + (the vectors `ν i · v_i` of the stretches `i` of a first list) + j · dir
         + (the vectors of the stretches of a second list)

where `j` is 0, or runs through `0 ≤ j < ν i` or `1 ≤ j ≤ ν i` for one stretch `i` (the cells of a
block in which the seam of that stretch is crossed, forwards or backwards), or through all numbers
(the cells of a period of the final highway).

A stretch may move the cells by several periods of its drift at a time (an `SDrift`, see `Lanes.lean`);
`v_i` is then that multiple of the drift, and so is `dir` for the block of a crossing.

A rule of a guard is an `EvQ`: a crossing names the length `q` of its block, which need not be 104
(see `Lanes.lean`). The steps between the rules are made in blocks of 104 steps, as in the other
checkers; this is a choice of the checker and no restriction.

`listFrom_sound`: for every choice `ν` of the numbers of periods, the member of the family reaches
the highway; from the time `104 B₀ + Σ q ν i`, the sum over the crossings before the block `B₀`
(of the stretch `i`, in a block of `q` steps), its ant stands only on cells of the entries; and from
the time `104 final + Σ q ν i`, the sum over all crossings, it moves by the drift in every 104
steps. For `B₀ = 0` the entries contain every cell that the ant of any member ever visits.

The proof does not use guards as derivations. `Reached σ As₀ V k τ As K` is the conclusion of the
Insertion Theorem itself, with a clock: after `k` steps the base run is in `τ`, after `k + K` steps
the stretched run is in the stretched `τ`, and until then its ant has stood on cells of `V` only.
The rules of `GuardedLV` are lemmas about `Reached` (`Reached.step`, `Reached.seamUp`, …), with the
proofs of the cases of `insertionL_visited`.
-/

namespace LangtonsAnt

/-! ### The Insertion Theorem with a clock -/

section Rules

variable {σ : State} {As₀ : List Layer} {V : Cell → Prop} {k : Nat} {τ : State} {K : Nat}

/-- The rule "step". -/
theorem Reached.step {As : List Layer} (h : Reached σ As₀ V k τ As K)
    (hs : All (fun A => Safe A.L A.s 1 τ) As) (hV : V (mvs As τ.pos)) :
    Reached σ As₀ V (k + 1) (step τ) As K := by
  refine ⟨h.stacked, by rw [run_add, h.base]; rfl, ?_, fun t ht => ?_⟩
  · have e : k + 1 + K = (k + K) + 1 := by omega
    rw [e, run_add, h.stretched]
    exact run_stack 1 h.stacked hs
  · by_cases h1 : t < k + K
    · exact h.visited t h1
    · have e : t = k + K := by omega
      rw [e, h.stretched, stack_pos]
      exact hV

end Rules

/-! ### Entries -/

/-! ### The cells of the block of a crossing -/

/-! ### The rules of the checker, with entries -/

section RulesV

variable {b : Block} {τ : State} (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
  {V : Cell → Prop} {k K : Nat} {bs : List Spec} {a : Spec} {inner : List Spec} {t : Int}

end RulesV

/-! ### The loop -/

/-! ### Families -/

end LangtonsAnt

section
open LangtonsAnt
variable {σ : State} {As₀ : List Layer} {V : Cell → Prop} {k : Nat} {τ : State} {K : Nat}

theorem solution {Q : Nat} {As : List Layer} (h : Reached σ As₀ V k τ As K)
    (hc : All (fun A => Clear A.L A.s Q τ) As) (hV : ∀ i, i < Q → V (mvs As (run i τ).pos)) :
    Reached σ As₀ V (k + Q) (run Q τ) As K := by
  have key : ∀ m, m ≤ Q → Reached σ As₀ V (k + m) (run m τ) As K := by
    intro m
    induction m with
    | zero => intro _; exact h
    | succ m ih =>
      intro hm
      rw [run_succ']
      exact (ih (by omega)).step (hc.imp (fun _ hA => hA.safeStep m (by omega))) (hV m (by omega))
  exact key Q (Nat.le_refl Q)

end
