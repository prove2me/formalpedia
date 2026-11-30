-- Prove2me | solution 1 for Kyprianou.Ch06.delayedInverseRewardTelescope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:52:37.217641+00:00
-- url     : https://prove2.me/submissions/245f7a96-3287-4266-96e6-0328e40d1cc2

import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.Tactic
open Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- At a finite chronological horizon the delayed-contact rewards telescope,
with error bounded by the final short-delay increment. -/
theorem solution {Omega : Type} (L : NNReal → Omega → NNReal)
    (w : Omega) (u : ℕ → NNReal) (e t : NNReal) (n : ℕ)
    (hm : Monotone (fun r => L r w)) (hc : Continuous (fun r => L r w))
    (hzero : L 0 w = 0) (hu0 : u 0 = 0)
    (hstep : ∀ i < n, inverseLocalTime L (L (u i+e) w) w =
      (u (i+1):WithTop NNReal))
    (ht : u n ≤ t)
    (hnext : (t:WithTop NNReal) < inverseLocalTime L (L (u n+e) w) w) :
    let reward (i : ℕ) := L (u i+e) w-L (u i) w
    L t w ≤ (∑ i ∈ Finset.range (n+1), reward i) ∧
      (∑ i ∈ Finset.range (n+1), reward i) ≤ L t w+reward n := by
  dsimp only
  let r (i : ℕ) := L (u i+e) w-L (u i) w
  have hsum : ∀ j ≤ n, (∑ i ∈ Finset.range j, r i) = L (u j) w := by
    intro j
    induction j with
    | zero => intro _; simp [hu0,hzero]
    | succ j ih =>
      intro hj
      have hj' : j < n := Nat.lt_of_succ_le hj
      have heq := (WorkerC.continuousInverseRestart L w hm hc hzero _ _ (hstep j hj')).1
      rw [Finset.sum_range_succ,ih hj'.le,heq]
      dsimp [r]
      exact add_tsub_cancel_of_le (hm (by simp))
  have htop : L t w ≤ L (u n+e) w := by
    by_contra! h
    have hle : inverseLocalTime L (L (u n+e) w) w ≤ (t:WithTop NNReal) :=
      sInf_le ⟨t,h,rfl⟩
    exact (not_lt_of_ge hle) hnext
  change L t w ≤ (∑ i ∈ Finset.range (n+1), r i) ∧
    (∑ i ∈ Finset.range (n+1), r i) ≤ L t w+r n
  rw [Finset.sum_range_succ,hsum n le_rfl]
  constructor
  · exact htop.trans (by dsimp [r]; rw [add_tsub_cancel_of_le (hm (by simp))])
  · exact add_le_add_left (hm ht) _
