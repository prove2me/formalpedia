-- Prove2me | solution 1 for RefractedLevy2010.Bridges.actualSmallJumpCompactCouplingExact
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:30:01.293942+00:00
-- url     : https://prove2.me/submissions/230c9a4e-aa12-45aa-8ea1-4397bb8378a2

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson
import Definitions.hex_58.hex_d5.Def_LeanLevy_RandomMeasure_PoissonMartingale
import Theorems.hex_30.hex_45.Thm_RefractedLevy2010_Bridges_compactMartingaleCauchyFromVariance
import Theorems.hex_e3.hex_2b.Thm_RefractedLevy2010_Bridges_negativePoissonCompensatedBandExact
import Theorems.hex_e8.hex_c1.Thm_RefractedLevy2010_Bridges_compensatedIntegralVariance
import Theorems.hex_7b.hex_a8.Thm_RefractedLevy2010_Bridges_negativeLevyCutoffTestTail
import Theorems.hex_0b.hex_83.Thm_RefractedLevy2010_Bridges_poissonIntegralPrefixMartingale
import Theorems.hex_1c.hex_d0.Thm_RefractedLevy2010_Bridges_measurableCompactUniformVersion

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → ℝ × ℝ)
    (hd : IsPoissonPointFamily K J ((volume : Measure ℝ).prod ν) P) :
    let μ := (volume : Measure ℝ).prod ν
    let Cut (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {z : ℝ | ((n:ℝ)+1)⁻¹ ≤ |z|}
    let F (n : ℕ) (t : ℝ≥0) := (Ioc (0:ℝ) (t:ℝ) ×ˢ Cut n).indicator (fun z : ℝ × ℝ => z.2)
    ∃ (M : ℕ → ℝ≥0 → Ω → ℝ) (ι : ℕ → ℕ) (G : ℝ≥0 → Ω → ℝ),
      StrictMono ι ∧
      (∀ n t,Measurable (M n t)) ∧ (∀ t,Measurable (G t)) ∧
      (∀ n t, ∃ hf : MemLp (F n t) 2 μ,
        M n t =ᵐ[P] compensatedPoissonIntegral hd (hf.toLp (F n t))) ∧
      (∀ n t ω,M n t ω = -(∫⁻ z in Ioc (0:ℝ) (t:ℝ) ×ˢ Cut n,ENNReal.ofReal (-z.2) ∂poissonRandomMeasure K J ω).toReal
        - (t:ℝ)*(∫ y in Cut n,y ∂ν)) ∧
      ∀ᵐ ω ∂P,∀ T : ℝ≥0,
        TendstoUniformlyOn (fun n t => M (ι n) t ω) (fun t => G t ω) atTop (Iic T) := by
  classical
  intro μ Cut F
  have hCm (n : ℕ) : MeasurableSet (Cut n) :=
    measurableSet_Ioo.inter (measurableSet_le measurable_const continuous_abs.measurable)
  have hCs (n : ℕ) : Cut n ⊆ Ioo (-1:ℝ) 0 := inter_subset_left
  have hCf (n : ℕ) : ν (Cut n) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (hν.measure_setOf_abs_ge_lt_top (by positivity))
  choose M hMs hEq hPath hR using fun n =>
    Bridges.negativePoissonCompensatedBandExact P ν K J hd (Cut n) (hCm n) (hCs n) (hCf n)
  have hM (n : ℕ) : Martingale (M n) (prmFiltration K J ν hd.measurable_count hd.measurable_point) P := by
    choose hf hE using hEq n
    let φ (t : ℝ≥0) := (hf t).toLp (F n t)
    apply Bridges.poissonIntegralPrefixMartingale hd φ _ (M n) (hMs n) hE
    intro s t hst
    filter_upwards [Lp.coeFn_sub (φ t) (φ s),(hf t).coeFn_toLp,(hf s).coeFn_toLp] with z hz ht hs hout
    change (φ t-φ s) z=0
    rw [hz,Pi.sub_apply,ht,hs]
    by_cases hb : z.2∈Cut n
    · have h : z.1 ≤ (s:ℝ) ∨ (t:ℝ) < z.1 := by
        by_contra! H
        exact hout ⟨⟨H.1,H.2⟩,mem_univ _⟩
      rcases h with h|h
      · have e : z ∈ Ioc (0:ℝ) (t:ℝ) ×ˢ Cut n ↔ z ∈ Ioc (0:ℝ) (s:ℝ) ×ˢ Cut n :=
          ⟨fun H => ⟨⟨H.1.1,h⟩,H.2⟩,fun H => ⟨⟨H.1.1,(H.1.2).trans (NNReal.coe_le_coe.mpr hst)⟩,H.2⟩⟩
        simp [F,indicator_apply,e]
      · have hT : z ∉ Ioc (0:ℝ) (t:ℝ) ×ˢ Cut n := fun H => h.not_ge H.1.2
        have hS : z ∉ Ioc (0:ℝ) (s:ℝ) ×ˢ Cut n :=
          fun H => hT ((prod_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst)) Subset.rfl) H)
        simp [F,indicator_of_notMem hT,indicator_of_notMem hS]
    · have hT : z ∉ Ioc (0:ℝ) (t:ℝ) ×ˢ Cut n := fun H => hb H.2
      have hS : z ∉ Ioc (0:ℝ) (s:ℝ) ×ˢ Cut n := fun H => hb H.2
      simp [F,indicator_of_notMem hT,indicator_of_notMem hS]
  have hVariance (n k : ℕ) (t : ℝ≥0) :
      Integrable (fun ω => (M n t ω-M k t ω)^2) P ∧
        (∫ ω,(M n t ω-M k t ω)^2 ∂P) =
          ((eLpNorm (fun z => F n t z-F k t z) 2 μ)^2).toReal := by
    obtain ⟨hf,hf'⟩ := hEq n t
    obtain ⟨hg,hg'⟩ := hEq k t
    exact Bridges.compensatedIntegralVariance hd _ _ hf hg _ _ hf' hg'
  have hv (t : ℝ≥0) (e : ℝ) (he : 0<e) :
      ∃ N : ℕ,∀ n≥N,∀ k≥N,(∫ ω,(M n t ω-M k t ω)^2 ∂P)<e := by
    obtain ⟨hLim,hBound⟩ := Bridges.negativeLevyCutoffTestTail ν hν t
    let Rem (n : ℕ) := ∫⁻ z in Ioo (-1:ℝ) 1 ∩ {z : ℝ | |z| < ((n:ℝ)+1)⁻¹},
        ENNReal.ofReal (z^2) ∂ν
    have hl : Tendsto (fun n => ENNReal.ofReal (t:ℝ)*Rem n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hLim (Or.inr ENNReal.ofReal_ne_top)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hl).2 _ (ENNReal.ofReal_pos.mpr he))
    have H (n k : ℕ) (hn : N≤n) (hnk : n≤k) :
        ((eLpNorm (fun z => F k t z-F n t z) 2 μ)^2).toReal < e := by
      have h := (hBound n k hnk).trans_lt (hN n hn)
      exact (ENNReal.toReal_lt_toReal (ne_top_of_lt h) ENNReal.ofReal_ne_top).mpr h |>.trans_eq
        (ENNReal.toReal_ofReal he.le)
    refine ⟨N,?_⟩
    intro n hn k hk
    rw [(hVariance n k t).2]
    by_cases hnk : n ≤ k
    · change ((eLpNorm (F n t-F k t) 2 μ)^2).toReal < e
      rw [eLpNorm_sub_comm]
      exact H n k hn hnk
    · exact H k n hk (le_of_not_ge hnk)
  obtain ⟨ι,hι,hL⟩ := Bridges.compactMartingaleCauchyFromVariance P _ M hM hR
    (fun n k t => (hVariance n k t).1) hv
  have hm (n : ℕ) (t : ℝ≥0) : Measurable (M n t) :=
    ((hMs n t).mono ((prmFiltration K J ν hd.measurable_count hd.measurable_point).le t)).measurable
  obtain ⟨G,hmG,hU⟩ := Bridges.measurableCompactUniformVersion P (M ∘ ι) Iic (fun n t => hm (ι n) t) hL
  exact ⟨M,ι,G,hι,hm,hmG,hEq,hPath,hU⟩
