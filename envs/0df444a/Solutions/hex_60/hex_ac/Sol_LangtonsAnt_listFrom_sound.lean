-- Prove2me | solution 1 for LangtonsAnt.listFrom_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:12.125216+00:00
-- url     : https://prove2.me/submissions/dd7ce267-6592-434c-9ab0-afa197b9e5ad

import Definitions.hex_34.hex_0b.Def_LangtonsAnt_ListsMany
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_5a.hex_2a.Thm_LangtonsAnt_HighwayCert_iter
import Theorems.hex_51.hex_cc.Thm_LangtonsAnt_Reached_after
import Theorems.hex_b5.hex_3b.Thm_LangtonsAnt_Reached_block
import Theorems.hex_97.hex_38.Thm_LangtonsAnt_applyEvsV_sound
import Theorems.hex_68.hex_c6.Thm_LangtonsAnt_clearChkS_sound
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_77.hex_eb.Thm_LangtonsAnt_ins_append
import Theorems.hex_6f.hex_b8.Thm_LangtonsAnt_loopLV_sound
import Theorems.hex_c0.hex_73.Thm_LangtonsAnt_memberL_eq
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_df.hex_3b.Thm_LangtonsAnt_stackedChk_sound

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

end Rules

/-! ### Entries -/

/-! ### The cells of the block of a crossing -/

/-! ### The rules of the checker, with entries -/

section RulesV

variable {b : Block} {τ : State} (ν : Nat → Nat) {σ : State} {As₀ : List Layer}
  {V : Cell → Prop} {k K : Nat} {bs : List Spec} {a : Spec} {inner : List Spec} {t : Int}

end RulesV

/-! ### The loop -/

theorem prefixT_sound (ν : Nat → Nat) {σ : State} {As₀ : List Layer} :
    ∀ (n B : Nat) (c : CSt) (cs : List Spec) (evs : List (Nat × EvQ)) (c₀ : CSt) (cs₀ : List Spec)
      (evs₀ : List (Nat × EvQ)) (ids : List (Nat × Nat)) (k K : Nat),
      prefixT n B c cs evs = some (c₀, cs₀, evs₀, ids) →
      Reached σ As₀ (fun _ => True) k c.abs (layers ν cs) K →
      Reached σ As₀ (fun _ => True) (k + P * n) c₀.abs (layers ν cs₀) (K + ins ν ids)
  | 0, _, c, cs, evs, c₀, cs₀, evs₀, ids, k, K, h, hg => by
    simp only [prefixT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _, rfl⟩ := h
    exact hg
  | n + 1, B, c, cs, evs, c₀, cs₀, evs₀, ids, k, K, h, hg => by
    have hb := mkBlock_ok c
    unfold prefixT at h
    cases hm : applyEvsV c (mkBlock c) B (eventsAt B evs).1 cs with
    | none => simp [hm] at h
    | some x =>
      obtain ⟨cs', L₁, ids₁⟩ := x
      simp only [hm] at h
      by_cases hcl : cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true
      · rw [if_pos hcl] at h
        cases hr : prefixT n (B + 1) (mkBlock c).c' cs' (eventsAt B evs).2 with
        | none => simp [hr] at h
        | some y =>
          obtain ⟨c₁, cs₁, evs₁, ids₂⟩ := y
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          have g := applyEvsV_sound hb ν _ cs cs' L₁ ids₁ K hm (fun _ _ => trivial) hg
          have hc : All (fun A => Clear A.L A.s P c.abs) (layers ν cs') :=
            all_layers ν (fun _ ha => clearChkS_sound hb.toQ ha) hcl
          have g' : Reached σ As₀ (fun _ => True) (k + P) (mkBlock c).c'.abs (layers ν cs') (K + ins ν ids₁) := by
            rw [hb.stop]
            exact g.block hc (fun _ _ => trivial)
          have g'' := prefixT_sound ν n (B + 1) _ cs' _ c₁ cs₁ evs₁ ids₂ (k + P) (K + ins ν ids₁) hr g'
          have e1 : k + P * (n + 1) = k + P + P * n := by rw [Nat.mul_succ]; omega
          have e2 : K + ins ν (ids₁ ++ ids₂) = K + ins ν ids₁ + ins ν ids₂ := by rw [ins_append]; omega
          rw [e1, e2]
          exact g''
      · rw [if_neg hcl] at h
        simp at h

/-! ### Families -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {ds : List (SDrift × Int)} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × EvQ)} {B₀ : Nat} {ids : List (Nat × Nat)} {L : List Entry} {ids' : List (Nat × Nat)}
    (h : listFrom ds cells w final evs B₀ = some (ids, L, ids')) (ν : Nat → Nat) :
    ReachesHighway w (memberL ν (specs0 0 ds) cells) ∧
    (∀ t, P * B₀ + ins ν ids ≤ t → Listed ν L (run t (memberL ν (specs0 0 ds) cells)).pos) ∧
    ∀ j, (run (P * final + ins ν ids + ins ν ids' + j + P) (memberL ν (specs0 0 ds) cells)).pos
      = (run (P * final + ins ν ids + ins ν ids' + j) (memberL ν (specs0 0 ds) cells)).pos + w.vec := by
  unfold listFrom at h
  by_cases h0 : (startChk (specs0 0 ds) cells && stackedChk (specs0 0 ds)) = true
  · rw [if_pos h0] at h
    rw [Bool.and_eq_true] at h0
    have hst := stackedChk_sound ν h0.2
    rw [← memberL_eq ν _ cells hst h0.1]
    cases hp : prefixT B₀ 0 (initC cells) (specs0 0 ds) evs with
    | none => simp [hp] at h
    | some x =>
      obtain ⟨c₀, cs₀, evs₀, ids₁⟩ := x
      cases hl : loopLV w final (final + 1) B₀ c₀ cs₀ evs₀ with
      | none => simp [hp, hl] at h
      | some y =>
        obtain ⟨L', ids₂⟩ := y
        simp only [hp, hl, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        -- the blocks before `B₀`
        have g₁ := prefixT_sound ν (σ := (initC cells).abs) (As₀ := layers ν (specs0 0 ds)) B₀ 0 (initC cells)
          (specs0 0 ds) evs c₀ cs₀ evs₀ ids₁ 0 0 hp (Reached.start hst)
        rw [initC_abs, Nat.zero_add, Nat.zero_add] at g₁
        -- the blocks from `B₀` on, as a run of the state at the start of the block `B₀`
        obtain ⟨n, τ, cs', r, hn, g₂, hcert, hside, hwy⟩ :=
          loopLV_sound w final ν (σ := c₀.abs) (As₀ := layers ν cs₀) (V := Listed ν L') (final + 1) B₀ c₀ cs₀
            evs₀ L' ids₂ 0 0 hl (fun _ hz => hz) (Reached.start g₁.stacked)
        generalize hk : 0 + P * n = k₂ at g₂
        generalize hK : 0 + ins ν ids₂ = K₂ at g₂
        obtain ⟨a, hmv, hpos⟩ := g₂.after P_pos hcert hside
        have hT : ∀ s, run (P * B₀ + ins ν ids₁ + s) (stack (layers ν (specs0 0 ds)) (ofCells cells))
            = run s (stack (layers ν cs₀) c₀.abs) := by
          intro s
          rw [run_add, g₁.stretched]
        have hlate : ∀ j, (run (P * B₀ + ins ν ids₁ + (k₂ + K₂ + j))
            (stack (layers ν (specs0 0 ds)) (ofCells cells))).pos = (run j τ).pos + a := by
          intro j
          rw [hT, hpos j]
        refine ⟨?_, ?_, ?_⟩
        · refine ⟨P * B₀ + ins ν ids₁ + (k₂ + K₂), fun j => ?_⟩
          have e : P * B₀ + ins ν ids₁ + (k₂ + K₂) + j + P
              = P * B₀ + ins ν ids₁ + (k₂ + K₂ + (j + P)) := by omega
          have e' : P * B₀ + ins ν ids₁ + (k₂ + K₂) + j
              = P * B₀ + ins ν ids₁ + (k₂ + K₂ + j) := by omega
          rw [e, e', hlate (j + P), hlate j, hcert.highway P_pos j]
          exact Cell.add_right_comm _ _ _
        · intro t ht
          have et : t = P * B₀ + ins ν ids₁ + (t - (P * B₀ + ins ν ids₁)) := by omega
          by_cases h1 : t - (P * B₀ + ins ν ids₁) < k₂ + K₂
          · rw [et, hT]
            exact g₂.visited _ h1
          · have ej : t = P * B₀ + ins ν ids₁ + (k₂ + K₂ +
                (t - (P * B₀ + ins ν ids₁) - (k₂ + K₂))) := by omega
            rw [ej, hlate]
            have hi : (t - (P * B₀ + ins ν ids₁) - (k₂ + K₂)) % P < P := Nat.mod_lt _ P_pos
            have hsplit := Nat.mod_add_div (t - (P * B₀ + ins ν ids₁) - (k₂ + K₂)) P
            rw [← hsplit, hcert.iter P_pos, Cell.add_right_comm, ← hmv _ (hcert.path _ hi)]
            exact hwy _ _ hi
        · intro j
          have hfin : P * final = P * B₀ + P * n := by rw [← hn, Nat.mul_add]
          have e : P * final + ins ν ids₁ + ins ν ids₂ + j + P
              = P * B₀ + ins ν ids₁ + (k₂ + K₂ + (j + P)) := by omega
          have e' : P * final + ins ν ids₁ + ins ν ids₂ + j
              = P * B₀ + ins ν ids₁ + (k₂ + K₂ + j) := by omega
          rw [e, e', hlate (j + P), hlate j, hcert.highway P_pos j]
          exact Cell.add_right_comm _ _ _
  · rw [if_neg h0] at h
    simp at h
