-- Prove2me | solution 1 for Mata2024.Bridges.switchEpochBracket
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:28:50.218759+00:00
-- url     : https://prove2.me/submissions/ef09ceab-ec04-401d-a8ec-362628f3e15a

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i : E) :
    ∀ᵐ ω ∂S.Pmap i,
      StrictMono (fun n => epoch S n ω) ∧ segmentIndex S 0 ω = 0 ∧ S.H 0 ω = i ∧ S.X 0 ω = 0 ∧
        ∀ t n, segmentIndex S t ω = n ↔ epoch S n ω ≤ t ∧ t < epoch S (n+1) ω := by
  filter_upwards [hS.2.2.2.2.2.2.1 i,hS.2.2.2.2.2.2.2.2.1 i] with ω ho hDriver
  have Hepoch (n : ℕ) : epoch S (n+1) ω = epoch S n ω + S.hold n ω := by
    exact Finset.sum_range_succ _ _
  have EStrict : StrictMono (fun n => epoch S n ω) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Hepoch]
    exact lt_add_of_pos_right _ (ho.2.1 n).1
  have hB (t : ℝ≥0) : BddAbove {n : ℕ | epoch S n ω ≤ t} := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ho.2.2.1.eventually_gt_atTop t)
    refine ⟨N,?_⟩
    intro n hn
    by_contra! h
    exact (hN n h.le).not_ge hn
  have hN (t : ℝ≥0) : {n : ℕ | epoch S n ω ≤ t}.Nonempty := ⟨0,by simp [epoch]⟩
  have H (t : ℝ≥0) (n : ℕ) :
      segmentIndex S t ω = n ↔ epoch S n ω ≤ t ∧ t < epoch S (n+1) ω := by
    constructor
    · intro he
      constructor
      · exact he ▸ Nat.sSup_mem (hN t) (hB t)
      · by_contra! h
        have hg := csSup_le_csSup (hB t) (Set.singleton_nonempty (n+1)) (by
          intro k hk
          rw [mem_singleton_iff.mp hk]
          exact h)
        have hle : n+1 ≤ segmentIndex S t ω := by simpa [segmentIndex] using hg
        omega
    · intro ⟨ht,hnext⟩
      apply le_antisymm
      · apply csSup_le (hN t)
        intro k hk
        by_contra! h
        exact hnext.not_ge ((EStrict.monotone (Nat.succ_le_iff.mpr h)).trans hk)
      · exact le_csSup (hB t) ht
  have hz : segmentIndex S 0 ω = 0 := (H 0 0).mpr
    ⟨by simp [epoch],by rw [Hepoch]; simpa [epoch] using (ho.2.1 0).1⟩
  have hState : S.H 0 ω = i := by rw [(ho.2.2.2 0).1,hz,ho.1]
  have hX : S.X 0 ω = 0 := by
    rw [(ho.2.2.2 0).2]
    simp [concatenated,hz,epoch,(hDriver 0 (S.state 0 ω)).1]
  exact ⟨EStrict,hz,hState,hX,H⟩
