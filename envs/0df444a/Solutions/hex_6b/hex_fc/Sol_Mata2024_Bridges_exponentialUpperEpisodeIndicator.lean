-- Prove2me | solution 1 for Mata2024.Bridges.exponentialUpperEpisodeIndicator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:02:31.536034+00:00
-- url     : https://prove2.me/submissions/f8c674ac-baf9-4dde-986e-e717df788cef

import Theorems.hex_26.hex_9f.Thm_Mata2024_Bridges_alternatingEpisodeCountDifference
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (q : ℝ) (hq : 0<q)
    (A B : ℕ→Ω→WithTop ℝ≥0)
    (hmA : ∀ n,Measurable (fun ω => (A n ω:ℝ≥0∞)))
    (hmB : ∀ n,Measurable (fun ω => (B n ω:ℝ≥0∞)))
    (hAF : ∀ᵐ ω ∂P, (∀ n, A n ω ≤ B n ω ∧ B n ω ≤ A (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < A n ω ∧ (t:WithTop ℝ≥0) < B n ω) :
    let N (E : ℕ→Ω→WithTop ℝ≥0) (z : Ω×ℝ) :=
      ∑' n, @ite ℝ≥0∞ ((E n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
        (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (E n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
    let S (n : ℕ) : Set (Ω×ℝ) := {z | A n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
      (z.2.toNNReal:WithTop ℝ≥0)<B n z.1}
    let m (z : Ω×ℝ) : ℝ := (⋃ n,S n).indicator 1 z
    (∀ n,MeasurableSet (S n)) ∧ Measurable m ∧ (∀ z,m z=0 ∨ m z=1) ∧
      (∀ᵐ z ∂P.prod (expMeasure q), (N A z).toReal-(N B z).toReal=m z) ∧
      (∀ᵐ z ∂P.prod (expMeasure q), ∀ i j,z∈S i → z∈S j → i=j) := by
  dsimp only
  letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let μ := P.prod (expMeasure q)
  let N (E : ℕ→Ω→WithTop ℝ≥0) (z : Ω×ℝ) :=
    ∑' n, @ite ℝ≥0∞ ((E n z.1:ℝ≥0∞) ≤ (z.2.toNNReal:ℝ≥0∞))
      (LinearOrder.toDecidableLE (α:=ℝ≥0∞) (E n z.1) (z.2.toNNReal:ℝ≥0∞)) 1 0
  let S (n : ℕ) : Set (Ω×ℝ) := {z | A n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
    (z.2.toNNReal:WithTop ℝ≥0)<B n z.1}
  let m (z : Ω×ℝ) : ℝ := (⋃ n,S n).indicator 1 z
  have hmT : Measurable (fun z : Ω×ℝ => (z.2.toNNReal:ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
  have hmS (n : ℕ) : MeasurableSet (S n) :=
    (measurableSet_le ((hmA n).comp measurable_fst) hmT).inter
      (measurableSet_lt hmT ((hmB n).comp measurable_fst))
  have hAF' : ∀ᵐ z : Ω×ℝ ∂μ, (∀ n, A n z.1 ≤ B n z.1 ∧ B n z.1 ≤ A (n+1) z.1) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < A n z.1 ∧ (t:WithTop ℝ≥0) < B n z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hAF
  refine ⟨hmS,measurable_const.indicator (MeasurableSet.iUnion hmS),?_,?_,?_⟩
  · intro z; by_cases h : z∈⋃ n,S n
    · exact Or.inr (indicator_of_mem h 1)
    · exact Or.inl (indicator_of_notMem h 1)
  · filter_upwards [hAF'] with z hz
    have H := Mata2024.Bridges.alternatingEpisodeCountDifference (fun n => A n z.1)
      (fun n => B n z.1) hz.1 z.2.toNNReal (hz.2 z.2.toNNReal)
    have h (E : ℕ→Ω→WithTop ℝ≥0) : N E z =
          ∑' n, if E n z.1≤(z.2.toNNReal:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0 := by
      unfold N
      congr 1
    change (N A z).toReal-(N B z).toReal=m z
    rw [h A,h B,H]
    by_cases hz' : z∈⋃ n,S n
    · have hE : ∃ n,A n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
          (z.2.toNNReal:WithTop ℝ≥0)<B n z.1 := mem_iUnion.mp hz'
      rw [if_pos hE,show m z = 1 from indicator_of_mem hz' 1]
    · have hE : ¬∃ n,A n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
          (z.2.toNNReal:WithTop ℝ≥0)<B n z.1 := fun e => hz' (mem_iUnion.mpr e)
      rw [if_neg hE,show m z = 0 from indicator_of_notMem hz' 1]
  · filter_upwards [hAF'] with z hz
    have hmono : Monotone (fun n => A n z.1) :=
      monotone_nat_of_le_succ (fun i => (hz.1 i).1.trans (hz.1 i).2)
    have H (i j : ℕ) (hij : i<j) (hi : z∈S i) (hj : z∈S j) : False :=
      (not_lt_of_ge ((hz.1 i).2.trans ((hmono (by omega : i+1≤j)).trans hj.1))) hi.2
    intro i j hi hj
    rcases lt_trichotomy i j with ht|ht|ht
    · exact (H i j ht hi hj).elim
    · exact ht
    · exact (H j i ht hj hi).elim
