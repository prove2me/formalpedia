-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4TransportFeedbackGridPolicy
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:55:13.101298+00:00
-- url     : https://prove2.me/submissions/8960072b-7e43-4125-a515-014585b1f71f

import Theorems.hex_e7.hex_55.Thm_Renaud2019_Parisian_Bridges_m4FeedbackGridActionMeasurable
import Theorems.hex_55.hex_ea.Thm_Renaud2019_Parisian_Bridges_m4RightContinuousStoppedSampling
import Theorems.hex_2e.hex_2b.Thm_Renaud2019_Parisian_Bridges_m4OrderedFiniteGridSums
import Theorems.hex_0d.hex_e1.Thm_Renaud2019_Parisian_Bridges_m4MaskStoppedGridPayments
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

/-- A chosen funded zero-start feedback grid can actually be delayed
until a stopping contact. It is switched off outside the contact event.
Its actions are measurable in the stopped node histories. -/
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (s : Ω → ℝ≥0) (h : ℝ≥0) (hh : 0 < h) (n : ℕ)
    (E : Set Ω)
    (hS : ∀ i : ℕ, IsStoppingTime 𝓕 (fun ω => ((s ω+(i:ℝ≥0)*h:ℝ≥0):WithTop ℝ≥0)))
    (hE : ∀ i, MeasurableSet[(hS i).measurableSpace] E)
    (hContact : ∀ ω ∈ E, x+L.X (s ω) ω = 0)
    (a : ℕ → ℝ → ℝ) (ha : ∀ i, Measurable (a i))
    (hFund : ∀ i z, 0 ≤ a i z ∧ a i z ≤ max 0 z) :
    let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
    let R (i : ℕ) (ω : Ω) := L.X (g i ω) ω-L.X (s ω) ω
    let B : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun i b ω => b ω+a i (R i ω-b ω))
    let d (i : ℕ) (ω : Ω) := a i (R i ω-B i ω)
    let D (t : ℝ≥0) (ω : Ω) := ∑ i : Fin n, if g i ω < t then E.indicator (d i) ω else 0
    IsParisianPolicy L x D ∧ (∀ t ω, t ≤ s ω → D t ω = 0) ∧
    (∀ ω u, ω ∈ E → D (s ω+u) ω = ∑ i : Fin n, if (i:ℝ≥0)*h < u then d i ω else 0) ∧
    (∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) = Measure.sum (fun i : Fin n =>
      ENNReal.ofReal (E.indicator (d i) ω) • Measure.dirac (g i ω:ℝ))) ∧
    ∀ i, Measurable[(hS i).measurableSpace] (d i) := by
  dsimp only
  let g (i : ℕ) (ω : Ω) := s ω+(i:ℝ≥0)*h
  let R (i : ℕ) (ω : Ω) := L.X (g i ω) ω-L.X (s ω) ω
  let B : ℕ → Ω → ℝ := Nat.rec (fun _ => 0) (fun i b ω => b ω+a i (R i ω-b ω))
  let d (i : ℕ) (ω : Ω) := a i (R i ω-B i ω)
  let D (t : ℝ≥0) (ω : Ω) := ∑ i : Fin n, if g i ω < t then E.indicator (d i) ω else 0
  have hg (ω : Ω) : StrictMono (fun i => g i ω) := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast hij) hh) _
  have hxS {i j : ℕ} (hij : i ≤ j) :
      (hS i).measurableSpace ≤ (hS j).measurableSpace :=
    (hS i).measurableSpace_mono (hS j) (fun ω => WithTop.coe_le_coe.mpr ((hg ω).monotone hij))
  have hs0 (ω : Ω) : g 0 ω = s ω := by simp [g]
  have hR (i : ℕ) : Measurable[(hS i).measurableSpace] (R i) := by
    have H (k : ℕ) := Bridges.m4RightContinuousStoppedSampling L.X L.adapted L.rightCont (g k) (hS k)
    have hX0 : Measurable[(hS i).measurableSpace] (fun ω => L.X (s ω) ω) := by
      simpa only [hs0] using (H 0).mono (hxS (Nat.zero_le i)) le_rfl
    exact (H i).sub hX0
  have H := Bridges.m4FeedbackGridActionMeasurable (fun i => (hS i).measurableSpace)
    (fun _ _ hij => hxS hij) R hR a ha hFund
  have hB (k : ℕ) (ω : Ω) : (∑ j ∈ Finset.range k, d j ω) = B k ω := by
    induction k with
    | zero => simp [B]
    | succ k ih => rw [Finset.sum_range_succ,ih] <;> rfl
  have hG (t : ℝ≥0) (ω : Ω) (he : ω ∈ E) :
      (∑ i : Fin n, if g i ω = t then d i ω else 0) ≤
        max 0 (x+L.X t ω-(∑ i : Fin n, if g i ω < t then d i ω else 0)) := by
    by_cases hnode : ∃ k < n, g k ω = t
    · obtain ⟨k,hk,rfl⟩ := hnode
      obtain ⟨hPrev,hNode⟩ := Bridges.m4OrderedFiniteGridSums (fun i => g i ω) (hg ω) (fun i => d i ω) n k hk
      rw [hPrev,hNode,hB k ω,show x+L.X (g k ω) ω = R k ω by
        unfold R; linarith only [hContact ω he]]
      exact (H.2 k ω).2
    · have hnot (i : Fin n) : ¬g i ω = t := fun h => hnode ⟨i,i.isLt,h⟩
      simp only [hnot,if_false,Finset.sum_const_zero]
      exact le_max_left _ _
  have H' := Bridges.m4MaskStoppedGridPayments L x n (fun i ω => (g i ω:ℝ≥0∞))
    (fun i => hS i) (fun i => d i) (fun i => (H.1 i).2) (fun i ω => (H.2 i ω).1) E
    (fun i => hE i) (fun t ω hE' => by simpa only [ENNReal.coe_lt_coe,ENNReal.coe_inj] using hG t ω hE')
  refine ⟨?_,?_,?_,?_,fun i => (H.1 i).2⟩
  · simpa only [ENNReal.coe_lt_coe] using H'.1
  · intro t ω ht
    have hNo (i : Fin n) : ¬g i ω < t := fun H => (show s ω ≤ g i ω from le_self_add).not_gt (H.trans_le ht)
    change (∑ i : Fin n, if g i ω < t then E.indicator (d i) ω else 0) = 0
    simp only [hNo,if_false,Finset.sum_const_zero]
  · intro ω u hw
    change (∑ i : Fin n, if g i ω < s ω+u then E.indicator (d i) ω else 0) =
      (∑ i : Fin n, if (i:ℝ≥0)*h < u then d i ω else 0)
    apply Finset.sum_congr rfl
    intro i _
    have hl : g i ω < s ω+u ↔ (i:ℝ≥0)*h < u := by simp [g]
    by_cases h : (i:ℝ≥0)*h < u
    · simp only [if_pos (hl.mpr h),if_pos h,Set.indicator_of_mem hw]
    · simp only [if_neg (fun hi => h (hl.mp hi)),if_neg h]
  · simpa only [ENNReal.coe_lt_coe,ENNReal.coe_lt_top,if_true,ENNReal.coe_toReal] using H'.2
