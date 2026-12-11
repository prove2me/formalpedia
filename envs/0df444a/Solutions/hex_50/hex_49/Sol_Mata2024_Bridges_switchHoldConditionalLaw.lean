-- Prove2me | solution 1 for Mata2024.Bridges.switchHoldConditionalLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:47:06.213892+00:00
-- url     : https://prove2.me/submissions/eb21449c-c4da-45d6-849a-c9d1a24715a6

import Theorems.hex_80.hex_fa.Thm_Mata2024_Bridges_scaledExponentialFromTails
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j l : E) (hjl : j ≠ l) (n : ℕ)
    (A : Set ((Fin (n+1) → E) × (Fin n → ℝ≥0))) (hA : MeasurableSet A) :
    let P := S.Pmap i
    let pre : Set Ω := {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j}
    let ev : Set Ω := {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l}
    let hold (ω : Ω) : ℝ := S.hold n ω
    (P.restrict ev).map hold =
      (P pre * ENNReal.ofReal (S.rate j l / exitRate S j)) • expMeasure (exitRate S j) := by
  dsimp only
  let P := S.Pmap i
  letI : IsProbabilityMeasure P := (hS.2.2.1 i).2.1
  let pre : Set Ω := {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j}
  let ev : Set Ω := {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l}
  let hold (ω : Ω) : ℝ := S.hold n ω
  let ν := (P.restrict ev).map hold
  let ρ := exitRate S j
  let m := P pre * ENNReal.ofReal (S.rate j l / ρ)
  have hρ : 0 < ρ := (hS.2.2.1 j).2.2.2.1
  have hh : Measurable hold := measurable_coe_nnreal_real.comp (hS.2.2.2.1 n).2
  have hHist : Measurable (chainHistory S n) := by
    exact (measurable_pi_lambda _ (fun k : Fin (n+1) => (hS.2.2.2.1 k.val).1)).prodMk
      (measurable_pi_lambda _ (fun k : Fin n => (hS.2.2.2.1 k.val).2))
  have hs₁ : MeasurableSet {ω | S.state n ω = j} :=
    (hS.2.1 {j}).preimage (hS.2.2.2.1 n).1
  have hs₂ : MeasurableSet {ω | S.state (n+1) ω = l} :=
    (hS.2.1 {l}).preimage (hS.2.2.2.1 (n+1)).1
  have hmE : MeasurableSet ev := (hA.preimage hHist).inter (hs₁.inter hs₂)
  have hLaw (t : ℝ≥0) :
      P {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l ∧ t < S.hold n ω} =
      P pre * ENNReal.ofReal (S.rate j l / ρ * Real.exp (-ρ*(t:ℝ))) :=
    hS.2.2.2.2.2.2.2.1 i n j l hjl t A hA
  have hRate : 0 ≤ S.rate j l / ρ :=
    div_nonneg (((hS.2.2.1 j).2.2.2.2 l hjl).1) hρ.le
  have hmu : ν univ = m := by
    rw [Measure.map_apply hh MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    have H : P ev = P {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l ∧
        0 < S.hold n ω} := by
      apply measure_congr
      filter_upwards [hS.2.2.2.2.2.2.1 i] with ω ho
      apply propext
      change (chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l) ↔ _
      change _ ↔ chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l ∧ 0 < S.hold n ω
      simp [(ho.2.1 n).1]
    rw [H,hLaw 0]
    simp [m]
  have hTail (t : ℝ) (ht : 0 ≤ t) : ν (Ioi t) = ν univ*ENNReal.ofReal (Real.exp (-ρ*t)) := by
    rw [Measure.map_apply hh measurableSet_Ioi,Measure.restrict_apply (measurableSet_Ioi.preimage hh)]
    have he : hold ⁻¹' Ioi t ∩ ev = {ω | chainHistory S n ω ∈ A ∧ S.state n ω = j ∧
        S.state (n+1) ω = l ∧ t.toNNReal < S.hold n ω} := by
      ext ω
      change (t < hold ω ∧ chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l) ↔ _
      change _ ↔ chainHistory S n ω ∈ A ∧ S.state n ω = j ∧ S.state (n+1) ω = l ∧ t.toNNReal < S.hold n ω
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht]
      dsimp [hold]
      tauto
    rw [he,hLaw t.toNNReal,Real.coe_toNNReal _ ht,hmu,ENNReal.ofReal_mul hRate,mul_assoc]
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (P.restrict ev) hold
  have H := Mata2024.Bridges.scaledExponentialFromTails ν ρ hρ hTail
  rwa [hmu] at H
