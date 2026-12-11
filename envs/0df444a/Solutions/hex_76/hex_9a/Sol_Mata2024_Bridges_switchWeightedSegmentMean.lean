-- Prove2me | solution 1 for Mata2024.Bridges.switchWeightedSegmentMean
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:15:50.836823+00:00
-- url     : https://prove2.me/submissions/7ad26e2f-8f46-4672-8bdd-4894b0153e5a

import Theorems.hex_b6.hex_a0.Thm_Mata2024_Bridges_switchDriverMarkChainIndep
import Theorems.hex_f1.hex_59.Thm_Mata2024_Bridges_switchWeightedConditionalCost
import Theorems.hex_b1.hex_7f.Thm_Mata2024_Bridges_linearRationalLevyEnvelope
import Theorems.hex_56.hex_9c.Thm_Mata2024_Bridges_measurableFiniteUnitEnvelope
import Theorems.hex_f6.hex_77.Thm_Mata2024_Bridges_weightedHoldReward
import Theorems.hex_8c.hex_25.Thm_Mata2024_Bridges_exponentialLinearMoment
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 960000

theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : SwitchStanding S)
    (i j k : E) (hjk : j ≠ k) (a : ℝ) :
    let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
      ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
    let W := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
      (∫⁻ ω in {ω | S.state n ω = j ∧ S.state (n+1) ω = k},
        W n ω * (G (S.hold n ω,S.driver (n,j) ω) +
          ENNReal.ofReal (|S.mark (n,j,k) ω|)) ∂S.Pmap i)
      ≤ C * ∫⁻ ω, W n ω ∂S.Pmap i := by
  dsimp only
  let G := fun z : ℝ≥0 × (ℝ≥0 → ℝ) =>
    ∑ l ∈ Finset.range (⌊(z.1 : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
      (|z.2 ((l : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-z.2 l|)
  have hg : Measurable G := Mata2024.Bridges.measurableFiniteUnitEnvelope
  have hMap := hS.1
  obtain ⟨_,_,_,hsState,hsDriver,hsMark,_,_,_,hsDL,hsML,_,_⟩ := hMap
  let P := S.Pmap i
  let r := exitRate S j
  let w (n : ℕ) (ω : Ω) := ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
  let B (n : ℕ) := {ω : Ω | S.state n ω = j ∧ S.state (n+1) ω = k}
  let c := ENNReal.ofReal (S.rate j k / r)
  have hr : 0 < r := (hS.1.2.2.1 j).2.2.2.1
  letI : IsProbabilityMeasure (S.Psingle j) := (hS.1.2.2.1 j).1
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let M := S.single j
  let N : Noba2021.Model (S.Psingle j) (S.Fsingle j) :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  obtain ⟨C,hC,hD⟩ := Mata2024.Bridges.linearRationalLevyEnvelope N (hS.2.1 j).1.1
  let J := ∫⁻ z : ℝ, ENNReal.ofReal (|z|) ∂S.jumpLaw j k
  have hJ : J < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => abs_nonneg z)).mp (hS.2.2 j k hjk).abs.2
  let ψ (t : ℝ) := C*(1+ENNReal.ofReal t)+J
  have hmψ : Measurable ψ := (measurable_const.mul
    (measurable_const.add ENNReal.measurable_ofReal)).add measurable_const
  have hψ₀ : Measurable (fun t : ℝ => 1+ENNReal.ofReal t) :=
    measurable_const.add ENNReal.measurable_ofReal
  have hψ₁ : Measurable (fun t : ℝ => C*(1+ENNReal.ofReal t)) :=
    hψ₀.const_mul C
  have hp0 : (∫⁻ t : ℝ, ψ t ∂expMeasure r) = C*(1+ENNReal.ofReal r⁻¹)+J := by
    change (∫⁻ t : ℝ, C*(1+ENNReal.ofReal t)+J ∂expMeasure r) = _
    rw [lintegral_add_left hψ₁,
      lintegral_const_mul C hψ₀,
      Mata2024.Bridges.exponentialLinearMoment r hr, lintegral_const,measure_univ,mul_one]
  let D := ∫⁻ t : ℝ, ψ t ∂expMeasure r
  have hDfin : D < ⊤ := by
    rw [show D = _ from hp0]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC
      (ENNReal.add_lt_top.mpr ⟨by simp,ENNReal.ofReal_lt_top⟩), hJ⟩
  refine ⟨c*D,ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin,fun n => ?_⟩
  obtain ⟨_,hID,hIM⟩ := Mata2024.Bridges.switchDriverMarkChainIndep S hS.1 i j k n
  have hmX (t : ℝ≥0) : Measurable (M.X t) := (M.adapted t).mono ((S.Fsingle j).le _) le_rfl
  have hdm (t : ℝ≥0) :
      (∫⁻ f, G (t,f) ∂P.map (S.driver (n,j))) ≤ C*(1+(t : ℝ≥0∞)) := by
    have hg' : Measurable (fun f => G (t,f)) := hg.comp (measurable_const.prodMk measurable_id)
    have hmap := hsDL i n j
    rw [show P.map (S.driver (n,j)) = (S.Psingle j).map (fun ω u => M.X u ω) from hmap,
      lintegral_map hg' (measurable_pi_lambda _ hmX)]
    exact hD t
  have hmark : P.map (S.mark (n,j,k)) = S.jumpLaw j k :=
    hsML i n j k hjk
  let gJ (z : ℝ≥0 × ℝ) := ENNReal.ofReal (|z.2|)
  have hmJ : Measurable gJ := ENNReal.measurable_ofReal.comp measurable_snd.abs
  have hdriver := Mata2024.Bridges.switchWeightedConditionalCost S hS.1 i j k n a
    (S.driver (n,j)) (hsDriver n j) hID G hg
  have hmarkCost := Mata2024.Bridges.switchWeightedConditionalCost S hS.1 i j k n a
    (S.mark (n,j,k)) (hsMark n j k) hIM gJ hmJ
  change (∫⁻ ω in B n, w n ω*G (S.hold n ω,S.driver (n,j) ω) ∂P) =
    (∫⁻ ω in B n, w n ω*(∫⁻ f,G (S.hold n ω,f) ∂P.map (S.driver (n,j))) ∂P) at hdriver
  change (∫⁻ ω in B n, w n ω*ENNReal.ofReal (|S.mark (n,j,k) ω|) ∂P) =
    (∫⁻ ω in B n, w n ω*(∫⁻ z,ENNReal.ofReal (|z|) ∂P.map (S.mark (n,j,k))) ∂P) at hmarkCost
  rw [hmark] at hmarkCost
  have hw : Measurable (w n) := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp
      ((measurable_coe_nnreal_real.comp (Finset.measurable_sum _ fun l _ =>
        (hsState l).2)).const_mul _))
  have hmg : Measurable (fun ω => G (S.hold n ω,S.driver (n,j) ω)) :=
    hg.comp ((hsState n).2.prodMk (hsDriver n j))
  change (∫⁻ ω in B n, w n ω*(G (S.hold n ω,S.driver (n,j) ω)+
    ENNReal.ofReal (|S.mark (n,j,k) ω|)) ∂P) ≤ (c*D)*∫⁻ ω,w n ω ∂P
  simp_rw [mul_add]
  have hmgW : Measurable (fun ω => w n ω * G (S.hold n ω,S.driver (n,j) ω)) :=
    hw.mul hmg
  rw [lintegral_add_left hmgW,hdriver,hmarkCost]
  have hi (ω : Ω) : C*(1+(S.hold n ω : ℝ≥0∞))+J = ψ (S.hold n ω : ℝ) := by
    simp [ψ,ENNReal.ofReal_coe_nnreal]
  calc
    _ ≤ (∫⁻ ω in B n, w n ω*(C*(1+(S.hold n ω : ℝ≥0∞))) ∂P) +
        ∫⁻ ω in B n, w n ω*J ∂P := by
      exact add_le_add (lintegral_mono fun ω => mul_le_mul' le_rfl (hdm _)) le_rfl
    _ = ∫⁻ ω in B n, w n ω * ψ (S.hold n ω : ℝ) ∂P := by
      simp_rw [← hi,mul_add]
      have hmwJ : Measurable (fun ω => w n ω * J) := hw.mul_const J
      rw [lintegral_add_right _ hmwJ]
    _ = c * (∫⁻ ω in {ω | S.state n ω = j}, w n ω ∂P) * D :=
      Mata2024.Bridges.weightedHoldReward S hS.1 i j k hjk n a ψ hmψ
    _ ≤ _ := by
      rw [mul_right_comm]
      exact mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
