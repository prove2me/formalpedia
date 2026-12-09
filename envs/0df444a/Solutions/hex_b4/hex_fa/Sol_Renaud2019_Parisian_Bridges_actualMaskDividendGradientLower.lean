-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualMaskDividendGradientLower
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:11:38.493822+00:00
-- url     : https://prove2.me/submissions/2a241c3b-1180-4221-bde5-6b17c8adeb4d

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_b6.hex_1a.Thm_Renaud2019_Parisian_Bridges_realProjectedPaymentPaths
import Theorems.hex_d0.hex_a3.Thm_Renaud2019_Parisian_Bridges_chronologicalMeanControlsFundedCash
import Theorems.hex_52.hex_e8.Thm_Renaud2019_Parisian_Bridges_dividendFixedHorizonMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x : ℝ) (hD : IsParisianPolicy L x D) (ω : Ω)
    (T C α M : ℝ) (hT : 0 ≤ T) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (d B : ℝ → ℝ) (hd : Continuous d) (hdb : ∀ y, ‖d y‖ ≤ M)
    (hmB : Measurable B) (hB : ∀ t, 0 ≤ B t ∧ B t ≤ 1)
    (hgrad : ∀ y ∈ Icc (0:ℝ) C, α ≤ d y)
    (S : ℝ → Set Ω) (hS : MeasurableSet {t : ℝ | ∀ s<t, ω ∈ S s})
    (hC : ∀ t > 0, (∀ s<t, ω ∈ S s) → riskProcess L x D t.toNNReal ω ≤ C) :
    let A := {t : ℝ | t ∈ Ioc 0 T ∧ (∀ s<t, ω ∈ S s)}
    let μ := (dividendMeasure D ω).restrict (Icc 0 (T+1))
    α*(∫ t in A, B t ∂μ) ≤
      ∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then
         B t*(∫ u in Ioo (0:ℝ) 1, d (x+L.X t.toNNReal ω-
           ((1-u)*D t.toNNReal ω+u*rightLimit D t.toNNReal ω))) else 0) ∂μ := by
  classical
  dsimp only
  let A := {t : ℝ | t ∈ Ioc 0 T ∧ (∀ s<t, ω ∈ S s)}
  let μ := (dividendMeasure D ω).restrict (Icc 0 (T+1))
  let X (s : ℝ) := L.X s.toNNReal ω
  let l (s : ℝ) := D s.toNNReal ω
  let r (s : ℝ) := rightLimit D s.toNNReal ω
  let U := riskProcess L x D
  have hmA : MeasurableSet A := measurableSet_Ioc.inter hS
  have hm : μ.restrict A ≤ dividendMeasure D ω :=
    Measure.restrict_le_self.trans Measure.restrict_le_self
  letI : IsFiniteMeasure μ := (Renaud2019.Parisian.Bridges.dividendFixedHorizonMeasure D hD.1 ω
    (T+1) (by linarith)).2.1
  obtain ⟨hmX,hml,hmr,_,_,_⟩ := Renaud2019.Parisian.Bridges.realProjectedPaymentPaths L D hD.1 ω
  have hNZ : ∀ᵐ t ∂μ.restrict A, ¬ (0 ≤ t ∧ U t.toNNReal ω < 0) := by
    have H := (Measure.le_iff'.mp hm) {s : ℝ | 0 ≤ s ∧ U s.toNNReal ω < 0}
    rw [hD.2.2.2 ω] at H
    simpa only [ae_iff,not_not,nonpos_iff_eq_zero] using H
  have hPos : ∀ᵐ t ∂μ.restrict A, x+X t-l t ∈ Icc (0:ℝ) C := by
    filter_upwards [hNZ,ae_restrict_mem (μ := μ) hmA] with t hn ht
    have ht' : t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) := ht
    change U t.toNNReal ω ∈ Icc 0 C
    exact ⟨le_of_not_gt (fun h => hn ⟨ht'.1.1.le,h⟩), hC t ht'.1.1 ht'.2⟩
  have hFund : ∀ᵐ t ∂μ.restrict A, 0 ≤ r t-l t ∧ r t-l t ≤ x+X t-l t := by
    filter_upwards [hPos] with t ht
    have H := hD.2.2.1 ω t.toNNReal
    change r t-l t ≤ max 0 (x+X t-l t) at H
    rw [max_eq_right ht.1] at H
    refine ⟨sub_nonneg.mpr ?_,H⟩
    exact le_csInf (Set.range_nonempty _) (fun y ⟨s,hs⟩ => hs ▸ hD.1.2.1 ω s.2.le)
  have H := Renaud2019.Parisian.Bridges.chronologicalMeanControlsFundedCash μ X l r B d
    hmX hml.measurable hmr hmB hd M hM hdb hB A hmA x C α hα hgrad hPos hFund
  let F (t : ℝ) := B t*(∫ u in Ioo (0:ℝ) 1, d (x+X t-((1-u)*l t+u*r t)))
  calc
    α*(∫ t in A, B t ∂μ) ≤ ∫ t in A, F t ∂μ := H
    _ = _ := by
      rw [← integral_indicator hmA]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      change A.indicator F t =
        (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then F t else 0)
      by_cases ht : t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s)
      · rw [indicator_of_mem (show t ∈ A from ht),if_pos ht]
      · rw [indicator_of_notMem (show t ∉ A from ht),if_neg ht]
