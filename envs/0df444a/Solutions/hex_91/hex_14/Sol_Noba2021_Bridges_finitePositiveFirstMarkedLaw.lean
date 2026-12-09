-- Prove2me | solution 1 for Noba2021.Bridges.finitePositiveFirstMarkedLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:39:37.357097+00:00
-- url     : https://prove2.me/submissions/98fc1131-6953-404c-bfdc-12c94346f569

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_7f.hex_19.Thm_finiteRateLethalFirstPointTailMarkFactorisationV9
import Theorems.hex_21.hex_6d.Thm_Noba2021_Bridges_levyFirstPositiveClockMarkMeasurable
import Theorems.hex_5d.hex_9b.Thm_Noba2021_Bridges_exponentialMarkProductFromTails
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : 0<ν univ)
    (J : ℝ≥0 → Ω → ℝ) (hJ : IsLevyProcess J P) (hJm : ∀ t, Measurable (J t))
    (C : Ω → ℝ≥0 → Set ℝ → ℕ) (hC : Kyprianou.Ch06.IsMarkedPoissonPointProcess P ν C)
    (hRaw : ∀ᵐ ω ∂P,
      let σ := sInf ((fun t : ℝ≥0 => (t:WithTop ℝ≥0)) '' {t | 0<t ∧ 0<C ω t univ})
      σ=firstAbove J 0 ω ∧ (σ ≠ ⊤ → 0<J (σ.untopD 0) ω ∧ 0<C ω (σ.untopD 0) {J (σ.untopD 0) ω})) :
    let τ (ω : Ω) := firstAbove J 0 ω
    let T (ω : Ω) : ℝ := (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
    let L (ω : Ω) := J ((τ ω).untopD 0) ω
    (∀ᵐ ω ∂P, τ ω≠⊤ ∧ 0<T ω ∧ 0<L ω) ∧ AEMeasurable T P ∧ AEMeasurable L P ∧
    P.map (fun ω => (T ω,L ω)) = (expMeasure (ν univ).toReal).prod ((ν univ)⁻¹ • ν) := by
  dsimp only
  let σ (ω : Ω) := sInf ((fun t : ℝ≥0 => (t:WithTop ℝ≥0)) '' {t | 0<t ∧ 0<C ω t univ})
  let τ (ω : Ω) := firstAbove J 0 ω
  let T (ω : Ω) : ℝ := (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
  let L (ω : Ω) := J ((τ ω).untopD 0) ω
  let mark (ω : Ω) := if σ ω=⊤ then (none : Option ℝ) else some (J ((σ ω).untopD 0) ω)
  let r := (ν univ).toReal
  let F : Measure ℝ := (ν univ)⁻¹ • ν
  have hn := measure_ne_top ν univ
  haveI : IsProbabilityMeasure F := ⟨by simp [F,ENNReal.inv_mul_cancel hν.ne' hn]⟩
  have hr : 0<r := ENNReal.toReal_pos hν.ne' hn
  have hMark : ∀ᵐ ω ∂P, (σ ω=⊤ → mark ω=none) ∧
      (σ ω≠⊤ → ∃ z, mark ω=some z ∧ 0<C ω ((σ ω).untopD 0) {z}) := by
    filter_upwards [hRaw] with ω ho
    have H := ho.2
    exact ⟨fun h => if_pos h, fun h => ⟨J ((σ ω).untopD 0) ω,if_neg h,(H h).2⟩⟩
  have ht := finiteRateLethalFirstPointTailMarkFactorisationV9 P ν C σ mark hC (fun _ => rfl) hMark hν
  have hOne : P {ω | ((0:ℝ≥0):WithTop ℝ≥0)<σ ω ∧ mark ω ∈ Option.some '' (univ : Set ℝ)}=1 := by
    rw [ht 0 univ MeasurableSet.univ]
    simp [ENNReal.div_self hν.ne' hn]
  obtain ⟨hτ,hL⟩ := Noba2021.Bridges.levyFirstPositiveClockMarkMeasurable P J hJ hJm
  let G : Set Ω := {ω | ((0:ℝ≥0):WithTop ℝ≥0)<σ ω ∧ mark ω ∈ Option.some '' (univ : Set ℝ)}
  have hEqG : (τ ⁻¹' (Ioi (0:ℝ≥0∞) ∩ ({⊤} : Set ℝ≥0∞)ᶜ)) =ᵐ[P] G := by
    filter_upwards [hRaw] with ω ho
    apply propext
    have H : σ ω=τ ω := ho.1
    change (0 < (τ ω:ℝ≥0∞) ∧ τ ω≠⊤) ↔ (_ ∧ mark ω ∈ Option.some '' (univ : Set ℝ))
    by_cases h : σ ω=⊤ <;> simp [mark,h,← H]
  have hGM : NullMeasurableSet G P := (hτ.nullMeasurableSet_preimage
    (measurableSet_Ioi.inter ((measurableSet_singleton (⊤ : ℝ≥0∞)).compl))).congr hEqG
  have hGood : ∀ᵐ ω ∂P, ((0:ℝ≥0):WithTop ℝ≥0)<σ ω ∧
      mark ω ∈ Option.some '' (univ : Set ℝ) := (mem_ae_iff_prob_eq_one₀ hGM).mpr hOne
  have hFirst : ∀ᵐ ω ∂P, τ ω≠⊤ ∧ 0<T ω ∧ 0<L ω := by
    filter_upwards [hRaw,hGood] with ω hR hG
    have hfin : σ ω≠⊤ := by
      intro h
      simpa [mark,h] using hG.2
    have he : σ ω=τ ω := hR.1
    have hT : 0<((σ ω).untopD 0:ℝ≥0) := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hfin
      rw [← hs,WithTop.untopD_coe]
      exact WithTop.coe_lt_coe.mp (hs.symm ▸ hG.1)
    exact ⟨he ▸ hfin,by simpa only [T,← he,NNReal.coe_pos] using hT,
      by simpa only [L,← he] using (hR.2 hfin).1⟩
  have hT : AEMeasurable T P := NNReal.continuous_coe.measurable.comp_aemeasurable
    ((WithTop.measurable_untopD _).comp_aemeasurable hτ)
  refine ⟨hFirst,hT,hL,Noba2021.Bridges.exponentialMarkProductFromTails P r hr F T L hT hL
    (hFirst.mono fun _ ho => ho.2.1) ?_⟩
  intro t ht0 B hB
  have hE : {ω | t<T ω ∧ L ω∈B} =ᵐ[P]
    {ω | ((t.toNNReal:ℝ≥0):WithTop ℝ≥0)<σ ω ∧ mark ω ∈ Option.some '' B} := by
    filter_upwards [hRaw,hFirst] with ω ho H
    have hS : σ ω=τ ω := ho.1
    have hF : σ ω≠⊤ := hS ▸ H.1
    have hLt : (((t.toNNReal:ℝ≥0):WithTop ℝ≥0)<σ ω) ↔ t<T ω := by
      obtain ⟨s,hs⟩ := WithTop.ne_top_iff_exists.mp hF
      change _ ↔ t < (((τ ω).untopD (0:ℝ≥0) : ℝ≥0) : ℝ)
      rw [← hS,← hs,WithTop.untopD_coe,WithTop.coe_lt_coe]
      exact Iff.symm (by simpa only [Real.coe_toNNReal t ht0] using
        (show (t.toNNReal:ℝ) < (s:ℝ) ↔ t.toNNReal < s from Iff.rfl))
    apply propext
    change (t<T ω ∧ L ω∈B) ↔ (_ ∧ mark ω ∈ Option.some '' B)
    have hLt' : (((t.toNNReal:ℝ≥0):WithTop ℝ≥0)<τ ω) ↔ t<T ω := hS ▸ hLt
    rw [← hLt]
    simp [mark,hF,L,hS,H.1]
  rw [measure_congr hE,ht _ _ hB,Real.coe_toNNReal _ ht0]
  simp [F,r,div_eq_mul_inv,mul_comm (ν B)]
