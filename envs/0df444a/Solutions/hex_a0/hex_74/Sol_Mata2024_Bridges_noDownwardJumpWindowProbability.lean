-- Prove2me | solution 1 for Mata2024.Bridges.noDownwardJumpWindowProbability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:17:02.352401+00:00
-- url     : https://prove2.me/submissions/5945e5a2-41cb-48b9-9c40-6b16c4211e32

import Theorems.hex_57.hex_d5.Thm_Mata2024_Bridges_levyNegativeFiniteBand
import Theorems.hex_8c.hex_81.Thm_Mata2024_Bridges_originalNegativeBandZeroCount
import Theorems.hex_4b.hex_ef.Thm_Mata2024_Bridges_originalNegativeBandCountMeasurable
import Theorems.hex_5f.hex_88.Thm_Mata2024_Bridges_negativeBandZeroCountPathEquivalence
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024 Kyprianou.Ch04
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hFin : M.ν (Iio (0:ℝ)) < ⊤) (T : ℝ≥0) :
    P {ω | ∀ t ∈ Ioc (0:ℝ≥0) T, leftLim (fun s => M.X s ω) t ≤ M.X t ω} =
      ENNReal.ofReal (Real.exp (-((T:ℝ)*(M.ν (Iio (0:ℝ))).toReal))) := by
  let a (n : ℕ) := -(1/((n:ℝ)+1))
  have ha (n : ℕ) : a n < 0 := neg_neg_of_pos (by positivity)
  have hMon : Monotone (fun n => Iic (a n)) := by
    intro m n h
    apply Iic_subset_Iic.mpr
    dsimp [a]
    exact neg_le_neg (one_div_le_one_div_of_le (by positivity) (add_le_add (Nat.cast_le.mpr h) le_rfl))
  have hu : (⋃ n,Iic (a n)) = Iio 0 := by
    ext x
    simp only [mem_iUnion,mem_Iic,mem_Iio]
    constructor
    · rintro ⟨n,h⟩
      exact h.trans_lt (ha n)
    · intro hx
      obtain ⟨n,hn⟩ := exists_nat_gt (1/(-x))
      refine ⟨n,?_⟩
      have H : 1/((n:ℝ)+1) ≤ -x := by
        apply (div_le_iff₀ (by positivity)).mpr
        have h := (div_lt_iff₀ (neg_pos.mpr hx)).mp hn
        nlinarith
      exact le_neg.mpr H
  let B (n : ℕ) := Ioc (0:ℝ) (T:ℝ) ×ˢ Iic (a n)
  let C (n : ℕ) : Set Ω := {ω |
    pathJumpMeasure M.X (fun u v => leftLim (fun s => M.X s v) u) ω (B n) = 0}
  have hmC (n : ℕ) : NullMeasurableSet (C n) P :=
    (Mata2024.Bridges.originalNegativeBandCountMeasurable M T (a n) (ha n)).nullMeasurableSet_preimage
      (measurableSet_singleton (0:ℝ≥0∞))
  have hAnti : Antitone C := by
    intro m n h ω hn
    have H : B m ⊆ B n := Set.prod_mono Subset.rfl (hMon h)
    exact le_antisymm ((measure_mono H).trans_eq hn) bot_le
  have H := tendsto_measure_iInter_atTop hmC hAnti ⟨0,measure_ne_top P _⟩
  have hEq (n : ℕ) : P (C n) = ENNReal.ofReal (Real.exp (-((T:ℝ)*(M.ν (Iic (a n))).toReal))) :=
    Mata2024.Bridges.originalNegativeBandZeroCount M T (a n) (ha n)
  have hν : Tendsto (fun n => M.ν (Iic (a n))) atTop (𝓝 (M.ν (Iio (0:ℝ)))) := by
    rw [← hu,hMon.measure_iUnion]
    exact tendsto_atTop_iSup (fun _ _ h => measure_mono (hMon h))
  have hν' := (ENNReal.tendsto_toReal hFin.ne).comp hν
  have hConv := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp ((hν'.const_mul (T:ℝ)).neg))
  have hC : P (⋂ n,C n) = ENNReal.ofReal (Real.exp (-((T:ℝ)*(M.ν (Iio (0:ℝ))).toReal))) := by
    apply tendsto_nhds_unique H
    simpa only [Function.comp_def,hEq] using hConv
  rw [← hC]
  apply measure_congr
  filter_upwards [M.levy.cadlag_ae] with ω ho
  have E (n : ℕ) : ω ∈ C n ↔ ∀ t ∈ Ioc (0:ℝ≥0) T, a n < M.X t ω-leftLim (fun s => M.X s ω) t := by
    exact Mata2024.Bridges.negativeBandZeroCountPathEquivalence (fun s => M.X s ω) ho T (a n) (ha n)
  apply propext
  change (∀ t ∈ Ioc (0:ℝ≥0) T, leftLim (fun s => M.X s ω) t ≤ M.X t ω) ↔ ω ∈ ⋂ n,C n
  rw [mem_iInter]
  simp_rw [E]
  constructor
  · intro h n t ht
    exact (ha n).trans_le (sub_nonneg.mpr (h t ht))
  · intro h t ht
    apply le_of_not_gt
    intro hlt
    have hh : M.X t ω-leftLim (fun s => M.X s ω) t < 0 := sub_neg.mpr hlt
    obtain ⟨n,hn⟩ : ∃ n, M.X t ω-leftLim (fun s => M.X s ω) t ∈ Iic (a n) := by
      rwa [← mem_iUnion,hu]
    exact (h n t ht).not_ge hn
