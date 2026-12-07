-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.bounded_to_infinite_jump_has_zero_probability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:22:06.745341+00:00
-- url     : https://prove2.me/submissions/3b494eb5-4a10-4ad0-a17b-f0379f1a3ea9

import Theorems.hex_ea.hex_73.Thm_Kyprianou_Ch10_ProgenyClock_positive_time_in_one_regular_grid_cell
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators
open Kyprianou.Ch10

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (x a : Time)
    (c : ℝ → ℝ)
    (hRate : Tendsto (fun h => c h / h) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hStep : ∀ (s h : Time),
        Y.law x ({w | Y.process s w ≤ (a : Mass)} ∩
          {w | Y.process (s+h) w = ⊤}) ≤ ENNReal.ofReal ((a : ℝ) * c h)) :
    Y.law x {w | ∃ τ : Time, 0 < τ ∧
      (∀ s < τ, Y.process s w ≤ (a : Mass)) ∧
      (∀ s ≥ τ, Y.process s w = ⊤)} = 0 := by
  let μ := Y.law x
  let E (b : ℕ) : Set Ω := {w | ∃ τ : Time, 0 < τ ∧ τ ≤ b ∧
    (∀ s < τ, Y.process s w ≤ (a : Mass)) ∧ (∀ s ≥ τ, Y.process s w = ⊤)}
  have H (b n : ℕ) : μ (E b) ≤ ENNReal.ofReal ((b : ℝ) * (a : ℝ) *
      (c (1 / ((n : ℝ)+1)) / (1 / ((n : ℝ)+1)))) := by
    let h : Time := 1 / (n+1 : Time)
    let m := b * (n+1)
    let G (k : Fin m) := {w | Y.process ((k : ℕ) * h) w ≤ (a : Mass)} ∩
      {w | Y.process ((k : ℕ) * h+h) w = ⊤}
    have hCover : E b ⊆ ⋃ k : Fin m, G k := by
      rintro w ⟨τ,hτ,hb,hpre,hpost⟩
      obtain ⟨k,h1,h2⟩ := Kyprianou.Ch10.ProgenyClock.positive_time_in_one_regular_grid_cell n b τ hτ hb
      exact mem_iUnion.mpr ⟨k,hpre _ h1,hpost _ h2⟩
    refine (measure_mono hCover).trans ((measure_iUnion_fintype_le μ G).trans ?_)
    calc
      _ ≤ ∑ _k : Fin m, ENNReal.ofReal ((a : ℝ) * c h) :=
        Finset.sum_le_sum fun k _ => hStep ((k : ℕ)*h) h
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
        have hreal : (h : ℝ) = 1 / ((n : ℝ)+1) := by simp [h]
        rw [hreal,show (m : ℝ) = (b : ℝ) * ((n : ℝ)+1) by simp [m]]
        field_simp [hn.ne']
        <;> ring
  have hT : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
    exact Eventually.of_forall fun n => (show (0 : ℝ) < 1 / ((n : ℝ)+1) from one_div_pos.mpr (by positivity))
  have hE (b : ℕ) : μ (E b) = 0 := by
    have hR := ((hRate.comp hT).const_mul ((b : ℝ) * (a : ℝ)))
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hR
    have hh' : Tendsto (fun n : ℕ => ENNReal.ofReal ((b : ℝ) * (a : ℝ) *
        (c (1 / ((n : ℝ)+1)) / (1 / ((n : ℝ)+1))))) atTop (𝓝 0) := by simpa [Function.comp_def] using hh
    exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hh' (Eventually.of_forall (H b))) bot_le
  have hEq : {w | ∃ τ : Time, 0 < τ ∧
      (∀ s < τ, Y.process s w ≤ (a : Mass)) ∧ (∀ s ≥ τ, Y.process s w = ⊤)} = ⋃ b, E b := by
    ext w
    constructor
    · rintro ⟨τ,hτ,hpre,hpost⟩
      obtain ⟨b,hb⟩ := exists_nat_ge τ
      exact mem_iUnion.mpr ⟨b,τ,hτ,hb,hpre,hpost⟩
    · intro hw
      obtain ⟨_,τ,hτ,_,hpre,hpost⟩ := mem_iUnion.mp hw
      exact ⟨τ,hτ,hpre,hpost⟩
  rw [hEq, measure_iUnion_null hE]

