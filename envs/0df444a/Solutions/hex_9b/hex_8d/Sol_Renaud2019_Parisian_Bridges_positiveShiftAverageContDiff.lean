-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveShiftAverageContDiff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:15:05.021365+00:00
-- url     : https://prove2.me/submissions/d9b90d97-500d-4304-a155-4631e0dc5db5

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal Convolution Topology
noncomputable section
set_option autoImplicit false

theorem solution (ρ g : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hρ : ContDiff ℝ ((↑(⊤ : ℕ∞) : WithTop ℕ∞)) ρ)
    (hρsupp : ∀ t ∉ Ioo (0:ℝ) ε, ρ t = 0)
    (hg : LocallyIntegrable g volume) :
    ContDiff ℝ ((↑(⊤ : ℕ∞) : WithTop ℕ∞)) (fun x => ∫ t in Ioo (0:ℝ) ε, ρ t*g (x+t)) := by
  let k (t : ℝ) := ρ (-t)
  have hk : ContDiff ℝ ((↑(⊤ : ℕ∞) : WithTop ℕ∞)) k := hρ.comp contDiff_neg
  have hc : HasCompactSupport k := by
    refine exists_compact_iff_hasCompactSupport.1 ⟨Icc (-ε) 0,isCompact_Icc,?_⟩
    intro x hx
    apply hρsupp
    intro H
    exact hx ⟨by linarith [H.2],by linarith [H.1]⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  letI : (volume : Measure ℝ).IsNegInvariant := ⟨by
    change Measure.map (fun x : ℝ => -x) volume = volume
    simpa using Real.map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)⟩
  have H := hc.contDiff_convolution_left (μ := (volume : Measure ℝ)) (n := ⊤) L hk hg
  have he (x : ℝ) :
      (k ⋆[L, volume] g) x = ∫ t in Ioo (0:ℝ) ε, ρ t*g (x+t) := by
    rw [convolution_def, ← integral_neg_eq_self,← MeasureTheory.integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    change ρ (- -t)*g (x- -t) =
      (Ioo (0:ℝ) ε).indicator (fun u => ρ u*g (x+u)) t
    rw [neg_neg,sub_neg_eq_add]
    by_cases h : t ∈ Ioo (0:ℝ) ε
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hρsupp t h,zero_mul]
  rw [← show (k ⋆[L, volume] g) = (fun x => ∫ t in Ioo (0:ℝ) ε, ρ t*g (x+t)) from funext he]
  exact H
