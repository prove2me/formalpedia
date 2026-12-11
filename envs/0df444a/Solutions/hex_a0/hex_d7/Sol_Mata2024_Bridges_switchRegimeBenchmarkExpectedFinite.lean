-- Prove2me | solution 1 for Mata2024.Bridges.switchRegimeBenchmarkExpectedFinite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:57:07.142945+00:00
-- url     : https://prove2.me/submissions/e8ee3ee1-80df-47f9-8c7c-7cc6953f2f8c

import Theorems.hex_0a.hex_38.Thm_Mata2024_Bridges_switchWeightedRegimeBenchmarkMean
import Theorems.hex_26.hex_91.Thm_Mata2024_Bridges_finiteStateIntegralPartition
import Theorems.hex_68.hex_98.Thm_Mata2024_Bridges_switchEpochDiscountGeometric
import Theorems.hex_2c.hex_a2.Thm_Mata2024_Bridges_discountedGeometricEnvelope
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (a : ℝ) (ha : 0 < a) (G : E → ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞)
    (hg : ∀ j, Measurable (G j)) (C : E → ℝ≥0∞) (hC : ∀ j, C j < ⊤)
    (hD : ∀ j (t : ℝ≥0), (∫⁻ ω,G j (t,fun u => (S.single j).X u ω) ∂S.Psingle j) ≤ C j*(1+(t : ℝ≥0∞))) :
    let W := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    let B := fun (n : ℕ) (ω : Ω) => G (S.state n ω) (S.hold n ω,S.driver (n,S.state n ω) ω)
    (∀ n, Measurable (B n)) ∧ (∫⁻ ω, ∑' n, W n ω * B n ω ∂S.Pmap i) < ⊤ := by
  classical
  dsimp only
  let P := S.Pmap i
  let W (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
  let Z (n : ℕ) (ω : Ω) := (S.state n ω,S.state (n+1) ω)
  let D (n : ℕ) (e : E×E) (ω : Ω) := G e.1 (S.hold n ω,S.driver (n,e.1) ω)
  let B (n : ℕ) (ω : Ω) := D n (Z n ω) ω
  letI : MeasurableSingletonClass E := ⟨fun j => hS.2.1 {j}⟩
  have hmZ (n : ℕ) : Measurable (Z n) :=
    (hS.2.2.2.1 n).1.prodMk (hS.2.2.2.1 (n+1)).1
  have hmB (n : ℕ) : Measurable (B n) := by
    let A (e : E×E) : Set Ω := {ω | Z n ω = e}
    have hmA (e : E×E) : MeasurableSet (A e) := (measurableSet_singleton e).preimage (hmZ n)
    have hmD (e : E×E) : Measurable (D n e) :=
      (hg e.1).comp ((hS.2.2.2.1 n).2.prodMk (hS.2.2.2.2.1 n e.1))
    have he : B n = fun ω => ∑ e : E×E, (A e).indicator (D n e) ω := by
      funext ω
      rw [Finset.sum_eq_single (Z n ω)]
      · exact (Set.indicator_of_mem (show ω ∈ A (Z n ω) from rfl) _).symm
      · intro e _ hh
        exact Set.indicator_of_notMem (show ω ∉ A e from Ne.symm hh) _
      · simp
    rw [he]
    exact Finset.measurable_sum _ fun e _ => (hmD e).indicator (hmA e)
  refine ⟨hmB,?_⟩
  have hmW (n : ℕ) : Measurable (W n) := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      ((measurable_coe_nnreal_real.comp (Finset.measurable_sum _ fun l _ =>
        (hS.2.2.2.1 l).2)).const_mul _))
  obtain ⟨ρ,hρ,hW⟩ := Mata2024.Bridges.switchEpochDiscountGeometric S hS i a ha
  have hCell (e : E×E) :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
        (∫⁻ ω in {ω | Z n ω = e}, W n ω * B n ω ∂P) ≤ C * ∫⁻ ω,W n ω ∂P := by
    have heq (n : ℕ) : {ω | Z n ω = e} = {ω : Ω | S.state n ω = e.1 ∧ S.state (n+1) ω = e.2} := by
      ext ω
      rcases e with ⟨e₁,e₂⟩
      simp only [Z,mem_setOf_eq,Prod.mk.injEq]
    by_cases hn : e.1 ≠ e.2
    · obtain ⟨C,hC,hc⟩ := Mata2024.Bridges.switchWeightedRegimeBenchmarkMean S hS i e.1 e.2 hn a
        (G e.1) (hg e.1) (C e.1) (hC e.1) (hD e.1)
      refine ⟨C,hC,fun n => ?_⟩
      have hb : (∫⁻ ω in {ω | Z n ω = e}, W n ω * D n e ω ∂P) ≤ C * ∫⁻ ω,W n ω ∂P := by
        rw [heq]
        exact hc n
      refine le_trans (le_of_eq ?_) hb
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem ((measurableSet_singleton e).preimage (hmZ n))] with ω hw
      have hw' : Z n ω = e := hw
      simp only [B,hw']
    · refine ⟨0,by simp,fun n => ?_⟩
      have hnull : P {ω | Z n ω = e} = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hS.2.2.2.2.2.2.1 i] with ω ho
        intro h
        have hmem : ω ∈ {v | Z n v = e} := h
        rw [heq n] at hmem
        change S.state n ω = e.1 ∧ S.state (n+1) ω = e.2 at hmem
        exact (ho.2.1 n).2 (hmem.2.trans ((not_ne_iff.mp hn).symm.trans hmem.1.symm))
      rw [Measure.restrict_eq_zero.mpr hnull,lintegral_zero_measure,zero_mul]
  choose D' hD' hBd using hCell
  have hCT : (∑ e : E×E, D' e) < ⊤ := ENNReal.sum_lt_top.mpr (fun e _ => hD' e)
  apply Mata2024.Bridges.discountedGeometricEnvelope P W B ρ (∑ e : E×E,D' e) hρ hCT hmW hmB hW
  intro n
  have hmDn (e : E×E) : MeasurableSet {ω | Z n ω = e} :=
    (measurableSet_singleton e).preimage (hmZ n)
  rw [Mata2024.Bridges.finiteStateIntegralPartition P (Z n) hmDn
    (fun ω => W n ω * B n ω),Finset.sum_mul]
  exact Finset.sum_le_sum (fun e _ => hBd e n)
