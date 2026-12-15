-- Prove2me | solution 1 for LangtonsAnt.loopV_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:53.083378+00:00
-- url     : https://prove2.me/submissions/d5263b81-3bc9-429f-afe7-3f169a2a73cf

import Definitions.hex_c4.hex_f6.Def_LangtonsAnt_CoverLists
import Theorems.hex_9b.hex_6d.Thm_LangtonsAnt_GuardedT_blockT
import Theorems.hex_3e.hex_dc.Thm_LangtonsAnt_aboveChk_sound
import Theorems.hex_3b.hex_c8.Thm_LangtonsAnt_applyEvsT_sound
import Theorems.hex_57.hex_14.Thm_LangtonsAnt_belowChk_sound
import Theorems.hex_ca.hex_80.Thm_LangtonsAnt_certChk_sound
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok

/-
The cells that the ant of a one-cell grid visits (`proofs/langtons_ant/two_black_cells.md`, Sections 4.1, 5
and 6.2), computed and proved in Lean.

* A *near* first cell `z1` is a single state. `nearData` runs it, finds its highway, and lists
  the cells of the ant from the time `t1` to `EXTRA` periods after the certificate, and the cells
  of the next period; a cell that the ant visits later is one of the latter, moved by a number of
  periods of the final highway. `nearCore` settles the two-cell states that arise: single states
  and families with one parameter (`nearCore_sound`).
* A *far* first cell is a member of a one-cell family: the base cell `z`, moved by `n` periods of
  the first highway. `farList` reads a guard of the family, tests it as `check1` does, and lists
  the cells of the ant of **every** member from the time `tmin + 104 n m₀` on, in the form of
  formula (4.1): cells that stay (`lo`), cells that move with the first cell (`hi`), cells of
  crossing blocks, which occur with `0, …, n` periods added (`cs`), and the cells of a period of
  the final highway (`qs`). `farList_sound` is formula (4.1). `farCore` settles the families of
  two-cell states that arise (`farCore_sound`).
-/

namespace LangtonsAnt

/-! ### Near first cells -/

/-! ### The rules of a block, with times and cells -/

/-! ### The part of a guard before the time `tmin` -/

/-! ### The part after `tmin`: the cells of the ant -/

theorem DenV.mono {d : Drift} {n : Nat} {lo hi cs lo' hi' cs' : List Cell} {y : Cell}
    (h : DenV d n lo hi cs y) (h1 : ∀ z, z ∈ lo → z ∈ lo') (h2 : ∀ z, z ∈ hi → z ∈ hi')
    (h3 : ∀ z, z ∈ cs → z ∈ cs') : DenV d n lo' hi' cs' y := by
  rcases h with h | ⟨z, hz, e⟩ | ⟨z, hz, j, hj, e⟩
  · exact Or.inl (h1 y h)
  · exact Or.inr (Or.inl ⟨z, h2 z hz, e⟩)
  · exact Or.inr (Or.inr ⟨z, h3 z hz, j, hj, e⟩)

/-- The cells of a block are in the list of the block. -/
theorem mem_block_ps (c : CSt) (i : Nat) (hi : i < P) : (run i c.abs).pos ∈ (mkBlock c).ps := by
  rw [(mkBlock_ok c).ps]
  exact mem_posList P c.abs i hi

/-! ### The lists of a far family -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {d w : Drift} {final : Nat} {τ₀ : State} {s₀ : Int} :
    ∀ (fuel B : Nat) (c : CSt) (s : Int) (evs : List (Nat × Ev)) (lo hi cs : List Cell)
      (cF : CSt) (f : Bool) (lo' hi' cs' : List Cell),
      loopV d w final fuel B c s evs lo hi cs = some (cF, f, lo', hi', cs') →
      (∀ n, ∃ k m, GuardedT d.lvl P n τ₀ s₀ k c.abs s m (DenV d n lo hi cs)) →
      ∃ (s' : Int) (R : Cell → Prop), HighwayCert P w.vec R cF.abs ∧
        ((f = true ∧ ∀ z, R z → s' ≤ d.lvl.lev z) ∨ (f = false ∧ ∀ z, R z → d.lvl.lev z < s')) ∧
        ∀ n, ∃ k m, GuardedT d.lvl P n τ₀ s₀ k cF.abs s' m (DenV d n lo' hi' cs')
| 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by simp [loopV] at h
  | fuel + 1, B, c, s, evs, lo, hi, cs, cF, f, lo', hi', cs', h, hinv => by
    unfold loopV at h
    have hb := mkBlock_ok c
    cases he : applyEvsT d (mkBlock c) (eventsOf B evs).1 s with
    | none => rw [he] at h; exact absurd h (by simp)
    | some r =>
      obtain ⟨s1, x⟩ := r
      rw [he] at h
      dsimp only at h
      -- the guard after the rules of the block, with the cells of the crossings in `cs`
      have hrules : ∀ n, ∃ k m, GuardedT d.lvl P n τ₀ s₀ k c.abs s1 m
          (DenV d n lo hi (if 0 < x then (mkBlock c).ps ++ cs else cs)) := by
        intro n
        obtain ⟨k, m, hg⟩ := hinv n
        refine ⟨k, m + x, GuardedT.weaken (applyEvsT_sound hb _ s s1 x m _ he hg) ?_⟩
        intro z hz
        rcases hz with hz | ⟨hx, j, i, hj, hi', ez⟩
        · refine hz.mono (fun _ h => h) (fun _ h => h) (fun y hy => ?_)
          by_cases hx : 0 < x
          · rw [if_pos hx]; exact List.mem_append_right _ hy
          · rw [if_neg hx]; exact hy
        · rw [if_pos hx]
          exact Or.inr (Or.inr ⟨_, List.mem_append_left _ (mem_block_ps c i hi'), j, hj, ez⟩)
      by_cases hB : B = final
      · rw [if_pos hB] at h
        by_cases hcert : certChk w (mkBlock c) (stripOf w (mkBlock c).ps) = true
        · rw [if_pos hcert] at h
          have cert := certChk_sound hb hcert
          by_cases hbel : belowChk d w (stripOf w (mkBlock c).ps) s1 = true
          · rw [if_pos hbel] at h
            have e := Option.some.inj h
            have e1 : c = cF := congrArg Prod.fst e
            have e2 : false = f := congrArg (fun p => p.2.1) e
            have e3 : lo = lo' := congrArg (fun p => p.2.2.1) e
            have e4 : hi = hi' := congrArg (fun p => p.2.2.2.1) e
            have e5 : (if 0 < x then (mkBlock c).ps ++ cs else cs) = cs' := congrArg (fun p => p.2.2.2.2) e
            rw [← e1, ← e2, ← e3, ← e4, ← e5]
            exact ⟨s1, _, cert, Or.inr ⟨rfl, belowChk_sound hbel⟩, hrules⟩
          · rw [if_neg hbel] at h
            by_cases habo : aboveChk d w (stripOf w (mkBlock c).ps) s1 = true
            · rw [if_pos habo] at h
              have e := Option.some.inj h
              have e1 : c = cF := congrArg Prod.fst e
              have e2 : true = f := congrArg (fun p => p.2.1) e
              have e3 : lo = lo' := congrArg (fun p => p.2.2.1) e
              have e4 : hi = hi' := congrArg (fun p => p.2.2.2.1) e
              have e5 : (if 0 < x then (mkBlock c).ps ++ cs else cs) = cs' := congrArg (fun p => p.2.2.2.2) e
              rw [← e1, ← e2, ← e3, ← e4, ← e5]
              exact ⟨s1, _, cert, Or.inl ⟨rfl, aboveChk_sound habo⟩, hrules⟩
            · rw [if_neg habo] at h
              exact absurd h (by simp)
        · rw [if_neg hcert] at h
          exact absurd h (by simp)
      · rw [if_neg hB] at h
        by_cases hc : clearChk d (mkBlock c).ps (mkBlock c).c'.pos s1 = true
        · rw [if_pos hc] at h
          -- the guard after the block
          have hblock : ∀ n, ∃ k m, GuardedT d.lvl P n τ₀ s₀ k (mkBlock c).c'.abs s1 m
              (fun z => DenV d n lo hi (if 0 < x then (mkBlock c).ps ++ cs else cs) z ∨
                ∃ i, i < P ∧ z = mv (decide (s1 ≤ d.lev c.pos)) n d (run i c.abs).pos) := by
            intro n
            obtain ⟨k, m, hg⟩ := hrules n
            have hstep : applyEvsT d (mkBlock c) [] s1 = some (s1, 0) := rfl
            have hg' := GuardedT.blockT hb hg hstep hc
            rw [← hb.stop] at hg'
            refine ⟨k + P, m + 0, GuardedT.weaken hg' ?_⟩
            intro z hz
            rcases hz with (hz | ⟨h0, _⟩) | hz
            · exact Or.inl hz
            · omega
            · exact Or.inr hz
          by_cases hx : 0 < x
          · rw [if_pos hx] at h
            apply solution fuel (B + 1) _ s1 _ _ _ _ cF f lo' hi' cs' h
            intro n
            obtain ⟨k, m, hg⟩ := hblock n
            refine ⟨k, m, GuardedT.weaken hg ?_⟩
            intro z hz
            rcases hz with hz | ⟨i, hi', ez⟩
            · rw [if_pos hx] at hz
              exact hz
            · refine Or.inr (Or.inr ⟨_, List.mem_append_left _ (mem_block_ps c i hi'), ?_⟩)
              cases hside : decide (s1 ≤ d.lev c.pos) with
              | false =>
                rw [hside] at ez
                exact ⟨0, Nat.zero_le n, by rw [ez, Cell.add_nsmul_zero]; rfl⟩
              | true =>
                rw [hside] at ez
                exact ⟨n, Nat.le_refl n, ez⟩
          · rw [if_neg hx] at h
            by_cases hside : s1 ≤ d.lev c.pos
            · rw [if_pos hside] at h
              apply solution fuel (B + 1) _ s1 _ _ _ _ cF f lo' hi' cs' h
              intro n
              obtain ⟨k, m, hg⟩ := hblock n
              refine ⟨k, m, GuardedT.weaken hg ?_⟩
              intro z hz
              rcases hz with hz | ⟨i, hi', ez⟩
              · rw [if_neg hx] at hz
                exact hz.mono (fun _ h => h) (fun _ h => List.mem_append_right _ h) (fun _ h => h)
              · rw [decide_eq_true hside] at ez
                exact Or.inr (Or.inl ⟨_, List.mem_append_left _ (mem_block_ps c i hi'), ez⟩)
            · rw [if_neg hside] at h
              apply solution fuel (B + 1) _ s1 _ _ _ _ cF f lo' hi' cs' h
              intro n
              obtain ⟨k, m, hg⟩ := hblock n
              refine ⟨k, m, GuardedT.weaken hg ?_⟩
              intro z hz
              rcases hz with hz | ⟨i, hi', ez⟩
              · rw [if_neg hx] at hz
                exact hz.mono (fun _ h => List.mem_append_right _ h) (fun _ h => h) (fun _ h => h)
              · rw [decide_eq_false hside] at ez
                refine Or.inl ?_
                rw [ez]
                exact List.mem_append_left _ (mem_block_ps c i hi')
        · rw [if_neg hc] at h
          exact absurd h (by simp)
