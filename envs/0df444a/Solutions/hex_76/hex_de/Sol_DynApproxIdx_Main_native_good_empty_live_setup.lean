-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_empty_live_setup
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T08:18:07.684391+00:00
-- url     : https://prove2.me/submissions/3415822c-e36a-4259-9493-9db1bcbd4089

import Definitions.hex_2a.hex_1e.Def_DynApproxIdx_Main_NativeGoodEmptyLiveSetup
import Theorems.hex_7b.hex_5e.Thm_DynApproxIdx_Main_native_good_empty_live_seed

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeGoodEmptyLiveSetup
open DynApproxIdx.Main.NativeEnterRejectedMode (scratch descriptor pattern snapshot width middle)

private theorem storeSeq_eval (R : ℕ) :
    ∀ (ws : List (ℕ × ℕ)) (s : RangeTree.RAM.NatState),
      (∀ p ∈ ws, p.1 < R ∧ RangeTree.RAM.Outside 64 p.1 ∧ p.2 < R) →
      RangeTree.RAM.BEval R (NativeGoodEmptyLiveSetup.storeSeq ws) s ws.length
        (applyWrites ws s) := by
  intro ws
  induction ws with
  | nil =>
      intro s _
      change RangeTree.RAM.Executes _ _ _ _ _ _ _
      exact RangeTree.RAM.Executes.skip s
  | cons p ps ih =>
      intro s valid
      rcases p with ⟨a, v⟩
      have hp := valid (a, v) (by simp)
      have htail : ∀ q ∈ ps, q.1 < R ∧ RangeTree.RAM.Outside 64 q.1 ∧ q.2 < R := by
        intro q hq
        exact valid q (by simp [hq])
      have one : RangeTree.RAM.BEval R (.store (.lit a) (.lit v)) s 1 (s.put a v) := by
        change RangeTree.RAM.Executes _ _ _ _ _ _ _
        apply RangeTree.RAM.Executes.store
        · simpa [RangeTree.RAM.Expr.small, RangeTree.RAM.Expr.eval] using hp.1
        · exact hp.2.1
        · simpa [RangeTree.RAM.Expr.small, RangeTree.RAM.Expr.eval] using hp.2.2
      have rest := ih (s.put a v) htail
      simpa only [NativeGoodEmptyLiveSetup.storeSeq, applyWrites, List.length_cons, Nat.add_comm] using
        (RangeTree.RAM.Executes.seq one rest)


theorem solution : DynApproxIdx.Main.NativeGoodEmptyLiveSetup.Spec := by
  intro R U inv B top s hU hinv hscratch htop htopR hB hBR hroom hR hinvR hdir hlen hhigh hflag
  have hInvR : inv < R := by omega
  have hscratch' : inv + 3 * U + 28 < R := by simpa [scratch] using hscratch
  have hinv' : 69 * U + 16 + 6 ≤ inv := by simpa [descriptor] using hinv
  have hinvDesc : 69 * U + 16 ≤ inv := by omega
  have hdescR : 69 * U + 16 ≤ R := Nat.le_of_lt (lt_of_le_of_lt hinvDesc hInvR)
  have hPatternR : pattern U inv < R := by change inv + U < R; omega
  have hSnapshotR : snapshot U inv < R := by change inv + 2 * U < R; omega
  have hWidthR : width U < R := by
    change 68 * U < R
    have hwd : 68 * U < 69 * U + 16 := by omega
    exact lt_of_lt_of_le hwd hdescR
  have hMiddleR : middle U < R := by
    change 69 * U + 8 < R
    have hm : 69 * U + 8 < 69 * U + 16 := by omega
    exact lt_of_lt_of_le hm hdescR
  have hDescriptorR : descriptor U < R := by change 69 * U + 16 < R; omega
  have validWrites : ∀ p ∈ writes U inv B top,
      p.1 < R ∧ RangeTree.RAM.Outside 64 p.1 ∧ p.2 < R := by
    intro p hp
    simp only [writes, List.mem_cons] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rcases h with ⟨rfl, rfl⟩
    all_goals
      constructor
      · omega
      · constructor
        · simp [RangeTree.RAM.Outside]
        · omega
    all_goals simp at *
  have eval₀ := storeSeq_eval R (NativeGoodEmptyLiveSetup.writes U inv B top) s validWrites
  have seedEq : applyWrites (NativeGoodEmptyLiveSetup.writes U inv B top) s =
      NativeGoodEmptyLiveSeed.seed U inv B top s := by
    simp [NativeGoodEmptyLiveSetup.writes, NativeGoodEmptyLiveSeed.seed, applyWrites,
      RangeTree.RAM.NatState.put, hdir]
  have eval : RangeTree.RAM.BEval R (NativeGoodEmptyLiveSetup.program U inv B top) s 11
      (NativeGoodEmptyLiveSeed.seed U inv B top s) := by
    rw [← seedEq]
    simpa [NativeGoodEmptyLiveSetup.program, NativeGoodEmptyLiveSetup.writes] using eval₀
  have live := native_good_empty_live_seed R U inv B top s
    hU hinv hscratch htop hB hroom hR hinvR hdir hlen hhigh hflag
  exact ⟨eval, live⟩

