-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.rankKernel_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:22:40.301533+00:00
-- url     : https://prove2.me/submissions/a76d890b-6bba-4414-9b78-8282f965070e

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode

import Definitions.hex_76.hex_ec.Def_AdaptiveRefresh_Main_RAMRunInvariants

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

private theorem ValidActiveTree.count {mem : ℕ → ℝ} {base : ℕ} {alive : ℕ → Bool}
    {depth node : ℕ} (h : ValidActiveTree mem base alive depth node) :
    mem (base + node) = (activeTreeLeaves alive depth node).length := by
  cases depth
  · exact h
  · exact h.1

private structure RankState (s : ArithmeticState) (base depth node : ℕ) (x : ℝ) : Prop where
  pc : s.pc = 6
  base_reg : s.nr 60 = base
  depth_reg : s.nr 61 = depth
  node_reg : s.nr 62 = node
  zero_reg : s.nr 66 = 0
  one_reg : s.nr 65 = 1
  target_reg : s.rr 62 = x
  running : s.halted = false

private theorem rank_setup (s : ArithmeticState) (base depth : ℕ) (u : ℝ)
    (hpc : s.pc = 0) (hh : s.halted = false) (hb : s.nr 60 = base)
    (hd : s.nr 61 = depth) (hu : s.rr 60 = u) :
    let a := (arithmeticStep rankKernel)^[6] s
    RankState a base depth 1 (u * s.rm (base + 1)) ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  simp [Function.iterate_succ_apply', arithmeticStep, rankKernel, hpc, hh, hb, hu]
  constructor <;> simp [hb, hd]

private theorem rank_continue (s : ArithmeticState) (base depth node : ℕ) (x : ℝ)
    (hs : RankState s base (depth + 1) node x) :
    let left := 2 * node
    let leftCount := s.rm (base + left)
    let a := (arithmeticStep rankKernel)^[9] s
    RankState a base depth (if leftCount ≤ x then left + 1 else left)
      (if leftCount ≤ x then x - leftCount else x) ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  let left := 2 * node
  let leftCount := s.rm (base + left)
  have hnode : node + node = left := by dsimp [left]; omega
  have hnonzero : ¬ depth + 1 ≤ 0 := by omega
  change RankState ((arithmeticStep rankKernel)^[9] s) base depth
    (if leftCount ≤ x then left + 1 else left) (if leftCount ≤ x then x - leftCount else x) ∧ _
  have hcount : s.rm (base + left) = leftCount := rfl
  by_cases hr : leftCount ≤ x
  · simp [Function.iterate_succ_apply', arithmeticStep, rankKernel, hs.pc, hs.running,
      hs.base_reg, hs.depth_reg, hs.node_reg, hs.zero_reg, hs.one_reg, hs.target_reg,
      hnode, hcount, hnonzero, hr]
    constructor <;> simp [hs.base_reg, hs.running, hs.zero_reg, hs.one_reg]
  · simp [Function.iterate_succ_apply', arithmeticStep, rankKernel, hs.pc, hs.running,
      hs.base_reg, hs.depth_reg, hs.node_reg, hs.zero_reg, hs.one_reg, hs.target_reg,
      hnode, hcount, hnonzero, hr]
    constructor <;> simp [hs.base_reg, hs.running, hs.zero_reg, hs.one_reg, hs.target_reg]

private theorem rank_finish (s : ArithmeticState) (base node : ℕ) (x : ℝ)
    (hs : RankState s base 0 node x) :
    arithmeticStep rankKernel s = {s with pc := 17} := by
  simp [arithmeticStep, rankKernel, hs.pc, hs.running, hs.depth_reg, hs.zero_reg]

private theorem rank_scan (s : ArithmeticState) (base depth node : ℕ) (x : ℝ) (alive : ℕ → Bool)
    (hs : RankState s base depth node x) (hcounts : ValidActiveTree s.rm base alive depth node)
    (hx0 : 0 ≤ x) (hxr : x < (activeTreeLeaves alive depth node).length) :
    let a := (arithmeticStep rankKernel)^[9 * depth + 1] s
    (activeTreeLeaves alive depth node)[⌊x⌋₊]? = some (a.nr 62) ∧ a.pc = 17 ∧
      a.halted = false ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  induction depth generalizing s node x with
  | zero =>
    have halive : alive node = true := by
      cases ha : alive node
      · simp [activeTreeLeaves, ha] at hxr
        linarith
      · rfl
    have hx1 : x < 1 := by simpa [activeTreeLeaves, halive] using hxr
    have hf : ⌊x⌋₊ = 0 := by
      have : ⌊x⌋₊ < 1 := (Nat.floor_lt hx0).mpr (by simpa using hx1)
      omega
    simp [Function.iterate_one, rank_finish s base node x hs, activeTreeLeaves, halive, hf,
      hs.node_reg, hs.running]
  | succ depth ih =>
    let a := (arithmeticStep rankKernel)^[9] s
    let left := 2 * node
    let L := activeTreeLeaves alive depth left
    let R := activeTreeLeaves alive depth (left+1)
    have htree : activeTreeLeaves alive (depth+1) node = L ++ R := rfl
    obtain ⟨_, hcL, hcR⟩ := hcounts
    have hleft : s.rm (base + left) = (L.length : ℝ) := hcL.count
    have hxsum : x < (L.length : ℝ) + R.length := by
      simpa [htree, List.length_append] using hxr
    obtain ⟨hstep, hn, hr⟩ := rank_continue s base depth node x hs
    change RankState a base depth (if s.rm (base + left) ≤ x then left + 1 else left)
      (if s.rm (base + left) ≤ x then x - s.rm (base + left) else x) at hstep
    rw [show 9 * (depth + 1) + 1 = (9 * depth + 1) + 9 by omega, Function.iterate_add_apply]
    change let r := (arithmeticStep rankKernel)^[9 * depth + 1] a
           (activeTreeLeaves alive (depth+1) node)[⌊x⌋₊]? = some (r.nr 62) ∧
           r.pc = 17 ∧ r.halted = false ∧ r.nm = s.nm ∧ r.rm = s.rm
    rw [htree]
    by_cases hgo : (L.length : ℝ) ≤ x
    · have ha : RankState a base depth (left+1) (x - L.length) := by
        simpa only [hleft, if_pos hgo] using hstep
      have hcr : ValidActiveTree a.rm base alive depth (left+1) := by rwa [hr]
      have hsub : 0 ≤ x - (L.length : ℝ) := sub_nonneg.mpr hgo
      have hlt : x - (L.length : ℝ) < (R.length : ℝ) := by linarith
      have hidx : L.length ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hgo
      obtain ⟨hout, hpc, hhalt, hnm, hrm⟩ := ih a (left+1) (x-L.length) ha hcr hsub hlt
      change R[⌊x - (L.length : ℝ)⌋₊]? = _ at hout
      rw [Nat.floor_sub_natCast] at hout
      rw [List.getElem?_append_right hidx]
      exact ⟨hout,hpc,hhalt,hnm.trans hn,hrm.trans hr⟩
    · have ha : RankState a base depth left x := by
        simpa only [hleft, if_neg hgo] using hstep
      have hcl : ValidActiveTree a.rm base alive depth left := by rwa [hr]
      have hlt : x < (L.length : ℝ) := lt_of_not_ge hgo
      have hidx : ⌊x⌋₊ < L.length := (Nat.floor_lt hx0).mpr hlt
      obtain ⟨hout, hpc, hhalt, hnm, hrm⟩ := ih a left x ha hcl hx0 hlt
      rw [List.getElem?_append_left hidx]
      exact ⟨hout,hpc,hhalt,hnm.trans hn,hrm.trans hr⟩

theorem _root_.solution (s : ArithmeticState) (base depth : ℕ) (u : ℝ) (alive : ℕ → Bool)
    (hpc : s.pc = 0) (hh : s.halted = false) (hb : s.nr 60 = base) (hd : s.nr 61 = depth)
    (hu' : s.rr 60 = u) (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hcounts : ValidActiveTree s.rm base alive depth 1)
    (hne : activeTreeLeaves alive depth 1 ≠ []) :
    let leaves := activeTreeLeaves alive depth 1
    let a := (arithmeticStep rankKernel)^[9 * depth + 7] s
    leaves[⌊u * (leaves.length : ℝ)⌋₊]? = some (a.nr 62) ∧
      a.pc = 17 ∧ a.halted = false ∧ a.nm = s.nm ∧ a.rm = s.rm := by
  let leaves := activeTreeLeaves alive depth 1
  let a := (arithmeticStep rankKernel)^[6] s
  obtain ⟨ha, hn, hr⟩ := rank_setup s base depth u hpc hh hb hd hu'
  have hc : s.rm (base + 1) = (leaves.length : ℝ) := hcounts.count
  rw [hc] at ha
  have htree : ValidActiveTree a.rm base alive depth 1 := by rwa [hr]
  have hpos : 0 < (leaves.length : ℝ) := by
    change leaves ≠ [] at hne
    have hlen : 0 < leaves.length := by
      cases he : leaves with
      | nil => exact (hne he).elim
      | cons _ _ => simp
    exact_mod_cast hlen
  have hx0 : 0 ≤ u * (leaves.length : ℝ) := mul_nonneg hu.1 hpos.le
  have hxr : u * (leaves.length : ℝ) < (leaves.length : ℝ) := by
    simpa using mul_lt_mul_of_pos_right hu.2 hpos
  obtain ⟨houtput,hpc',hh',hn',hr'⟩ :=
    rank_scan a base depth 1 (u * leaves.length) alive ha htree hx0 hxr
  rw [show 9 * depth + 7 = (9 * depth + 1) + 6 by omega, Function.iterate_add_apply]
  exact ⟨houtput,hpc',hh',hn'.trans hn,hr'.trans hr⟩

end AdaptiveRefresh.Main.RAMImplementation


