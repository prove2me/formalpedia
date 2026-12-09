-- Prove2me | solution 1 for Noba2021.Bridges.scaledPositiveLimitGivesRegularity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:25:26.661721+00:00
-- url     : https://prove2.me/submissions/895ce26b-fd7f-415c-ad03-ed8d33714589

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (hτX : τ=firstAbove X 0)
    (t : ℕ → ℝ≥0) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (μ : ℕ → ProbabilityMeasure ℝ)
    (hμ : ∀ n, (μ n : Measure ℝ)=P.map (fun ω => X (t n) ω/(t n:ℝ)))
    (hXm : ∀ n, Measurable (X (t n))) (b : ℝ) (hb : 0<b)
    (hWeak : Tendsto μ atTop (𝓝 (⟨Measure.dirac b,inferInstance⟩ : ProbabilityMeasure ℝ))) :
    ∀ᵐ ω ∂P, τ ω=0 := by
  have H := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hWeak (G:=Ioi (0:ℝ)) isOpen_Ioi
  have hm : (Measure.dirac b) (Ioi (0:ℝ))=1 := (dirac_eq_one_iff_mem measurableSet_Ioi).mpr hb
  change Measure.dirac b (Ioi (0:ℝ)) ≤ liminf (fun n => (μ n : Measure ℝ) (Ioi (0:ℝ))) atTop at H
  rw [hm] at H
  have hProb (s : ℝ≥0) (hs : 0<s) : P {ω | τ ω≤(s:WithTop ℝ≥0)}=1 := by
    let A := {ω | τ ω≤(s:WithTop ℝ≥0)}
    have HX : ∀ᶠ n in atTop, (μ n : Measure ℝ) (Ioi (0:ℝ)) ≤ P A := by
      filter_upwards [ht₀.eventually (gt_mem_nhds hs)] with n hn
      rw [hμ,Measure.map_apply ((hXm n).div_const _) measurableSet_Ioi]
      apply measure_mono
      intro ω hω
      have hPos : 0<X (t n) ω :=
        (div_pos_iff_of_pos_right (show (0:ℝ)<(t n:ℝ) by exact_mod_cast ht n)).mp hω
      have Hτ := sInf_le (show (t n:WithTop ℝ≥0)∈
        {r | ∃ u : ℝ≥0, 0<u ∧ (0:ℝ)<X u ω ∧ r=(u:WithTop ℝ≥0)} from ⟨t n,ht n,hPos,rfl⟩)
      change firstAbove X 0 ω≤(t n:WithTop ℝ≥0) at Hτ
      change τ ω≤(s:WithTop ℝ≥0)
      rw [hτX]
      exact Hτ.trans (WithTop.coe_le_coe.mpr hn.le)
    exact le_antisymm prob_le_one (H.trans (liminf_le_of_frequently_le' HX.frequently))
  have hAll : ∀ᵐ ω ∂P, ∀ n, τ ω≤(t n:WithTop ℝ≥0) := ae_all_iff.mpr (fun n =>
    (mem_ae_iff_prob_eq_one (measurableSet_le hτ measurable_const)).mpr (hProb (t n) (ht n)))
  filter_upwards [hAll] with ω ho
  by_contra! h
  have hp : (0:WithTop ℝ≥0)<τ ω := lt_of_le_of_ne bot_le (Ne.symm h)
  cases h0 : τ ω with
  | top => exact ((ne_top_of_le_ne_top WithTop.coe_ne_top (ho 0)) h0).elim
  | coe r =>
    have H₀ : (0:ℝ≥0)<r := by rw [h0] at hp; exact WithTop.coe_lt_coe.mp hp
    obtain ⟨n,hn⟩ := (ht₀.eventually (gt_mem_nhds H₀)).exists
    have H₁ := ho n
    rw [h0] at H₁
    exact hn.not_ge (WithTop.coe_le_coe.mp H₁)
