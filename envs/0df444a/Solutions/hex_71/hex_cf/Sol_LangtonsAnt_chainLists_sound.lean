-- Prove2me | solution 1 for LangtonsAnt.chainLists_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:37:12.715468+00:00
-- url     : https://prove2.me/submissions/e8ab96e7-e60e-4425-9266-1af6a4db9863

import Definitions.hex_bf.hex_af.Def_LangtonsAnt_ChainLists
import Theorems.hex_e7.hex_4e.Thm_LangtonsAnt_Clear_safe
import Theorems.hex_c2.hex_83.Thm_LangtonsAnt_HighwayCert_highway
import Theorems.hex_5a.hex_2a.Thm_LangtonsAnt_HighwayCert_iter
import Theorems.hex_51.hex_cc.Thm_LangtonsAnt_Reached_after
import Theorems.hex_b5.hex_3b.Thm_LangtonsAnt_Reached_block
import Theorems.hex_f0.hex_77.Thm_LangtonsAnt_Safe_mono
import Theorems.hex_97.hex_38.Thm_LangtonsAnt_applyEvsV_sound
import Theorems.hex_68.hex_c6.Thm_LangtonsAnt_clearChkS_sound
import Theorems.hex_97.hex_52.Thm_LangtonsAnt_exists_of_mem_posList
import Theorems.hex_8f.hex_1e.Thm_LangtonsAnt_initC_abs
import Theorems.hex_77.hex_eb.Thm_LangtonsAnt_ins_append
import Theorems.hex_6f.hex_b8.Thm_LangtonsAnt_loopLV_sound
import Theorems.hex_00.hex_b6.Thm_LangtonsAnt_mem_posList
import Theorems.hex_c0.hex_73.Thm_LangtonsAnt_memberL_eq
import Theorems.hex_b1.hex_25.Thm_LangtonsAnt_mkBlock_ok
import Theorems.hex_35.hex_93.Thm_LangtonsAnt_moveBy_eq
import Theorems.hex_fc.hex_dd.Thm_LangtonsAnt_mvs_layers
import Theorems.hex_33.hex_66.Thm_LangtonsAnt_prefixV_sound
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_26.hex_f2.Thm_LangtonsAnt_run_stack
import Theorems.hex_7f.hex_6e.Thm_LangtonsAnt_stack_pos
import Theorems.hex_df.hex_3b.Thm_LangtonsAnt_stackedChk_sound

/-
The cells of the ant of a family before and after a time of its run.

`listFrom` (`ListsMany.lean`) lists the cells on which the ant of every member of a family stands
from the start of a block on. A covering of contact chains needs more of the same guard: the last
cell of a state is met at a time `tb` of the base run, and what is asked for are the cells on
which the ant of a member stands after the corresponding time of its own run.

`chainLists` reads what `listFrom` reads, and the time `tb`. If it accepts the guard, it returns

* `pre`: the crossings before the time `tb`, so that the time `tb` of the base run is the time
  `tb + ins ν pre` of the run of the member `ν`;
* `steps`, `cross`: entries for the cells on which the ant of a member stands before that time: the
  cells of the steps of the blocks, and the cells of the blocks of the crossings;
* `post`: entries for the cells on which it stands from that time on;
* `specs`: the stretches, with their seams, at that time.

`chainLists_sound`: every member reaches the highway; before the time `tb + ins ν pre` its ant
stands on cells of `steps` and `cross` only, and on every cell of `steps` it does stand; from that
time on it stands on cells of `post` only; and at that time it stands on the cell of the base run
at the time `tb`, moved by the stretches as they are then.
-/

namespace LangtonsAnt

/-! ### Parts of a block -/

theorem Clear.mono {L : Leveling} {s : Int} {k : Nat} {σ : State} (h : Clear L s k σ) {i : Nat}
    (hi : i ≤ k) : Clear L s i σ := by
  rcases h with h | h
  · exact Or.inl (fun j hj => h j (by omega))
  · exact Or.inr (fun j hj => h j (by omega))

theorem Clear.shift {L : Leveling} {s : Int} {k : Nat} {σ : State} (h : Clear L s k σ) {r : Nat}
    (hr : r ≤ k) : Clear L s (k - r) (run r σ) := by
  rcases h with h | h
  · exact Or.inl (fun j hj => by rw [← run_add]; exact h (r + j) (by omega))
  · exact Or.inr (fun j hj => by rw [← run_add]; exact h (r + j) (by omega))

theorem posList_take : ∀ (n : Nat) (σ : State) (r : Nat), r ≤ n → (posList n σ).take r = posList r σ
  | _, _, 0, _ => by simp [posList]
  | 0, _, r + 1, h => by omega
  | n + 1, σ, r + 1, h => by
    show (σ.pos :: posList n (step σ)).take (r + 1) = σ.pos :: posList r (step σ)
    rw [List.take_succ_cons, posList_take n (step σ) r (by omega)]

theorem posList_drop : ∀ (n : Nat) (σ : State) (r : Nat), r ≤ n →
    (posList n σ).drop r = posList (n - r) (run r σ)
  | _, _, 0, _ => by simp [run]
  | 0, _, r + 1, h => by omega
  | n + 1, σ, r + 1, h => by
    show (σ.pos :: posList n (step σ)).drop (r + 1) = posList (n + 1 - (r + 1)) (run (r + 1) σ)
    have e : n + 1 - (r + 1) = n - r := by omega
    rw [List.drop_succ_cons, posList_drop n (step σ) r (by omega), run_succ, e]

theorem Listed.mono {ν : Nat → Nat} {L₁ L₂ : List Entry} {z : Cell} (h : Listed ν L₁ z)
    (hsub : ∀ e, e ∈ L₁ → e ∈ L₂) : Listed ν L₂ z := by
  obtain ⟨e, he, hj⟩ := h
  exact ⟨e, hsub e he, hj⟩

/-- During steps in which the base run keeps clear of every seam, the ant of the stretched run is
on the cell of the base run, moved by the stack. -/
theorem Reached.pos_block {σ : State} {As₀ : List Layer} {V : Cell → Prop} {k : Nat} {τ : State}
    {As : List Layer} {K : Nat} (h : Reached σ As₀ V k τ As K) {Q : Nat}
    (hc : All (fun A => Clear A.L A.s Q τ) As) (i : Nat) (hi : i ≤ Q) :
    (run (k + K + i) (stack As₀ σ)).pos = mvs As (run i τ).pos := by
  rw [run_add, h.stretched, run_stack i h.stacked (hc.imp (fun _ hA => hA.safe.mono hi)), stack_pos]

/-! ### The blocks before a block, with their entries -/

/-! ### The lists before and after a time -/

end LangtonsAnt

open LangtonsAnt in
theorem solution {ds : List (SDrift × Int)} {cells : List Cell} {w : Drift} {final : Nat}
    {evs : List (Nat × EvQ)} {tb : Nat} {CL : ChainL}
    (h : chainLists ds cells w final evs tb = some CL) (ν : Nat → Nat) :
    ReachesHighway w (memberL ν (specs0 0 ds) cells) ∧
    (∀ t, t < tb + ins ν CL.pre →
      Listed ν (CL.steps ++ CL.cross) (run t (memberL ν (specs0 0 ds) cells)).pos) ∧
    (∀ e, e ∈ CL.steps → ∃ t, t < tb + ins ν CL.pre ∧
      (run t (memberL ν (specs0 0 ds) cells)).pos = e.at ν 0) ∧
    (∀ t, tb + ins ν CL.pre ≤ t → Listed ν CL.post (run t (memberL ν (specs0 0 ds) cells)).pos) ∧
    (run (tb + ins ν CL.pre) (memberL ν (specs0 0 ds) cells)).pos
      = moveBy ν CL.specs (run tb (ofCells cells)).pos := by
  unfold chainLists at h
  by_cases h0 : (startChk (specs0 0 ds) cells && stackedChk (specs0 0 ds)) = true
  · rw [if_pos h0] at h
    rw [Bool.and_eq_true] at h0
    have hst := stackedChk_sound ν h0.2
    rw [← memberL_eq ν _ cells hst h0.1]
    cases hp : prefixV (tb / P) 0 (initC cells) (specs0 0 ds) evs with
    | none => simp [hp] at h
    | some x =>
      obtain ⟨c, cs, evs', ids, S, X⟩ := x
      simp only [hp] at h
      cases hm : applyEvsV c (mkBlock c) (tb / P) (eventsAt (tb / P) evs').1 cs with
      | none => simp [hm] at h
      | some y =>
        obtain ⟨cs', L₀, ids₀⟩ := y
        simp only [hm] at h
        by_cases hcl : cs'.all (fun a => clearChkS a.d (mkBlock c).ps (mkBlock c).c'.pos a.s) = true
        · rw [if_pos hcl] at h
          cases hl : loopLV w final (final + 1) (tb / P + 1) (mkBlock c).c' cs' (eventsAt (tb / P) evs').2 with
          | none => simp [hl] at h
          | some u =>
            obtain ⟨L', ids₂⟩ := u
            simp only [hl, Option.some.injEq] at h
            subst h
            have hb := mkBlock_ok c
            have hr : tb % P < P := Nat.mod_lt _ P_pos
            have htb : P * (tb / P) + tb % P = tb := Nat.div_add_mod _ _
            have eK : ins ν (ids ++ ids₀) = ins ν ids + ins ν ids₀ := ins_append ν ids ids₀
            have htake : (mkBlock c).ps.take (tb % P) = posList (tb % P) c.abs := by
              rw [hb.ps, posList_take P c.abs (tb % P) (by omega)]
            have hdrop : (mkBlock c).ps.drop (tb % P) = posList (P - tb % P) (run (tb % P) c.abs) := by
              rw [hb.ps, posList_drop P c.abs (tb % P) (by omega)]
            -- the blocks before the block of the time `tb`
            obtain ⟨g₁, hex₁⟩ := prefixV_sound ν (σ := (initC cells).abs) (As₀ := layers ν (specs0 0 ds))
              (V := Listed ν ((S ++ stepEntries (tb / P) cs' ((mkBlock c).ps.take (tb % P))) ++ (X ++ L₀)))
              (tb / P) 0 (initC cells) (specs0 0 ds) evs c cs evs' ids S X 0 0 hp
              (fun z hz => hz.mono (fun e he => List.mem_append_left _ (List.mem_append_left _ he)))
              (fun z hz => hz.mono (fun e he => List.mem_append_right _ (List.mem_append_left _ he)))
              (Reached.start hst)
            rw [initC_abs, Nat.zero_add, Nat.zero_add] at g₁
            rw [initC_abs, Nat.zero_add, Nat.zero_add] at hex₁
            -- the rules of that block
            have g₂ := applyEvsV_sound hb ν _ cs cs' L₀ ids₀ _ hm
              (fun z hz => hz.mono (fun e he => List.mem_append_right _ (List.mem_append_right _ he))) g₁
            have hc : All (fun A => Clear A.L A.s P c.abs) (layers ν cs') :=
              all_layers ν (fun _ ha => clearChkS_sound hb.toQ ha) hcl
            -- its steps before the time `tb`
            have hsteps : ∀ i, i < tb % P →
                Listed ν ((S ++ stepEntries (tb / P) cs' ((mkBlock c).ps.take (tb % P))) ++ (X ++ L₀))
                  (mvs (layers ν cs') (run i c.abs).pos) := by
              intro i hi
              rw [mvs_layers ν g₂.stacked, moveBy_eq]
              refine Listed.mono (L₁ := stepEntries (tb / P) cs' ((mkBlock c).ps.take (tb % P)))
                ⟨⟨(run i c.abs).pos, movedOf cs' (run i c.abs).pos, .mm, .point, [], tb / P⟩, ?_, 0, rfl, ?_⟩
                (fun e he => List.mem_append_left _ (List.mem_append_right _ he))
              · exact List.mem_map.mpr ⟨(run i c.abs).pos, by rw [htake]; exact mem_posList _ c.abs i hi, rfl⟩
              · exact (Cell.add_nsmul_zero _ _).symm
            have g₃ := g₂.block (Q := tb % P) (hc.imp (fun _ hA => hA.mono (by omega))) hsteps
            have eT : tb + ins ν (ids ++ ids₀) = P * (tb / P) + tb % P + (ins ν ids + ins ν ids₀) := by
              rw [eK]; omega
            -- from the time `tb` on: a run of the state at that time
            have hc' : All (fun A => Clear A.L A.s (P - tb % P) (run (tb % P) c.abs)) (layers ν cs') :=
              hc.imp (fun _ hA => hA.shift (by omega))
            have hsteps' : ∀ i, i < P - tb % P →
                Listed ν (stepEntries (tb / P) cs' ((mkBlock c).ps.drop (tb % P)) ++ L')
                  (mvs (layers ν cs') (run i (run (tb % P) c.abs)).pos) := by
              intro i hi
              rw [mvs_layers ν g₃.stacked, moveBy_eq]
              refine Listed.append_left
                ⟨⟨(run i (run (tb % P) c.abs)).pos, movedOf cs' (run i (run (tb % P) c.abs)).pos, .mm, .point,
                  [], tb / P⟩, ?_, 0, rfl, ?_⟩
              · exact List.mem_map.mpr ⟨(run i (run (tb % P) c.abs)).pos,
                  by rw [hdrop]; exact mem_posList _ _ i hi, rfl⟩
              · exact (Cell.add_nsmul_zero _ _).symm
            have g₄ := (Reached.start (σ := run (tb % P) c.abs)
              (V := Listed ν (stepEntries (tb / P) cs' ((mkBlock c).ps.drop (tb % P)) ++ L'))
              g₃.stacked).block hc' hsteps'
            have eend : run (P - tb % P) (run (tb % P) c.abs) = (mkBlock c).c'.abs := by
              rw [← run_add, hb.stop]
              have e : tb % P + (P - tb % P) = P := by omega
              rw [e]
            rw [eend] at g₄
            obtain ⟨n, τ, cs'', rr, hn, g₅, hcert, hside, hwy⟩ :=
              loopLV_sound w final ν (σ := run (tb % P) c.abs) (As₀ := layers ν cs')
                (V := Listed ν (stepEntries (tb / P) cs' ((mkBlock c).ps.drop (tb % P)) ++ L'))
                (final + 1) (tb / P + 1) (mkBlock c).c' cs' _ L' ids₂ (0 + (P - tb % P)) 0 hl
                (fun _ hz => hz.append_right) g₄
            generalize hk : 0 + (P - tb % P) + P * n = k₂ at g₅
            generalize hK : 0 + ins ν ids₂ = K₂ at g₅
            obtain ⟨a, hmv, hpos⟩ := g₅.after P_pos hcert hside
            have hT : ∀ s, run (tb + ins ν (ids ++ ids₀) + s) (stack (layers ν (specs0 0 ds)) (ofCells cells))
                = run s (stack (layers ν cs') (run (tb % P) c.abs)) := by
              intro s
              rw [run_add, eT, g₃.stretched]
            have hlate : ∀ j, (run (tb + ins ν (ids ++ ids₀) + (k₂ + K₂ + j))
                (stack (layers ν (specs0 0 ds)) (ofCells cells))).pos = (run j τ).pos + a := by
              intro j
              rw [hT, hpos j]
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · -- the highway
              refine ⟨tb + ins ν (ids ++ ids₀) + (k₂ + K₂), fun j => ?_⟩
              have e : tb + ins ν (ids ++ ids₀) + (k₂ + K₂) + j + P
                  = tb + ins ν (ids ++ ids₀) + (k₂ + K₂ + (j + P)) := by omega
              have e' : tb + ins ν (ids ++ ids₀) + (k₂ + K₂) + j
                  = tb + ins ν (ids ++ ids₀) + (k₂ + K₂ + j) := by omega
              rw [e, e', hlate (j + P), hlate j, hcert.highway P_pos j]
              exact Cell.add_right_comm _ _ _
            · -- before the time
              intro t ht
              exact g₃.visited t (by rw [← eT]; exact ht)
            · -- the cells of the steps before the time are visited
              intro e he
              rcases List.mem_append.mp he with he | he
              · obtain ⟨t, ht, e'⟩ := hex₁ e he
                exact ⟨t, by rw [eT]; omega, e'⟩
              · unfold stepEntries at he
                obtain ⟨p, hp', rfl⟩ := List.mem_map.mp he
                rw [htake] at hp'
                obtain ⟨i, hi, rfl⟩ := exists_of_mem_posList _ c.abs p hp'
                refine ⟨P * (tb / P) + (ins ν ids + ins ν ids₀) + i, by rw [eT]; omega, ?_⟩
                rw [g₂.pos_block hc i (by omega), mvs_layers ν g₂.stacked, moveBy_eq]
                exact (Cell.add_nsmul_zero _ _).symm
            · -- from the time on
              intro t ht
              dsimp only at ht
              have et : t = tb + ins ν (ids ++ ids₀) + (t - (tb + ins ν (ids ++ ids₀))) := by omega
              by_cases h1 : t - (tb + ins ν (ids ++ ids₀)) < k₂ + K₂
              · rw [et, hT]
                exact g₅.visited _ h1
              · have ej : t = tb + ins ν (ids ++ ids₀) + (k₂ + K₂ +
                    (t - (tb + ins ν (ids ++ ids₀)) - (k₂ + K₂))) := by omega
                rw [ej, hlate]
                have hi : (t - (tb + ins ν (ids ++ ids₀)) - (k₂ + K₂)) % P < P := Nat.mod_lt _ P_pos
                have hsplit := Nat.mod_add_div (t - (tb + ins ν (ids ++ ids₀)) - (k₂ + K₂)) P
                rw [← hsplit, hcert.iter P_pos, Cell.add_right_comm, ← hmv _ (hcert.path _ hi)]
                exact hwy _ _ hi
            · -- at the time
              show (run (tb + ins ν (ids ++ ids₀)) (stack (layers ν (specs0 0 ds)) (ofCells cells))).pos
                = moveBy ν cs' (run tb (ofCells cells)).pos
              rw [eT, g₃.stretched, stack_pos, mvs_layers ν g₃.stacked, ← g₁.base, ← run_add, htb]
        · rw [if_neg hcl] at h
          simp at h
  · rw [if_neg h0] at h
    simp at h
