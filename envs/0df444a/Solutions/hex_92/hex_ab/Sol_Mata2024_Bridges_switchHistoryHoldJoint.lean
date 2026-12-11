-- Prove2me | solution 1 for Mata2024.Bridges.switchHistoryHoldJoint
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:14:00.377212+00:00
-- url     : https://prove2.me/submissions/13f58741-dd8e-46f5-9ceb-f8d9b93e1dc7

import Theorems.hex_50.hex_49.Thm_Mata2024_Bridges_switchHoldConditionalLaw
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : IsMAP S) (i j l : E) (hjl : j ≠ l) (n : ℕ) :
    let P := S.Pmap i
    let B : Set Ω := {ω | S.state n ω = j}
    let C : Set Ω := {ω | S.state (n+1) ω = l}
    let c := ENNReal.ofReal (S.rate j l / exitRate S j)
    (P.restrict (B∩C)).map (fun ω => (chainHistory S n ω,(S.hold n ω : ℝ))) =
      ((c • ((P.restrict B).map (chainHistory S n))).prod (expMeasure (exitRate S j))) := by
  dsimp only
  let P := S.Pmap i
  letI : IsProbabilityMeasure P := (hS.2.2.1 i).2.1
  let W := chainHistory S n
  let Z (ω : Ω) : ℝ := S.hold n ω
  let B : Set Ω := {ω | S.state n ω = j}
  let C : Set Ω := {ω | S.state (n+1) ω = l}
  let f (ω : Ω) := (W ω,Z ω)
  let c := ENNReal.ofReal (S.rate j l / exitRate S j)
  have hW : Measurable W :=
    (measurable_pi_lambda _ (fun k : Fin (n+1) => (hS.2.2.2.1 k.val).1)).prodMk
      (measurable_pi_lambda _ (fun k : Fin n => (hS.2.2.2.1 k.val).2))
  have hZ : Measurable Z := measurable_coe_nnreal_real.comp (hS.2.2.2.1 n).2
  have hm : Measurable f := hW.prodMk hZ
  have hB : MeasurableSet B := (hS.2.1 {j}).preimage (hS.2.2.2.1 n).1
  have hC : MeasurableSet C := (hS.2.1 {l}).preimage (hS.2.2.2.1 (n+1)).1
  letI : IsFiniteMeasure ((P.restrict (B∩C)).map f) := Measure.isFiniteMeasure_map _ _
  letI : IsProbabilityMeasure (expMeasure (exitRate S j)) :=
    isProbabilityMeasure_expMeasure (hS.2.2.1 j).2.2.2.1
  change (P.restrict (B∩C)).map f = (((c • ((P.restrict B).map W)) : Measure _).prod (expMeasure (exitRate S j)))
  let μ := (P.restrict (B∩C)).map f
  let η := (P.restrict B).map W
  let ρ := expMeasure (exitRate S j)
  have slice (X : Set _) (hX : MeasurableSet X) :
      (μ.restrict (X ×ˢ (univ : Set ℝ))).map Prod.snd = (c * η X) • ρ := by
    have hcyl : f ⁻¹' (X ×ˢ (univ : Set ℝ)) = W ⁻¹' X := by
      ext w
      simp [f]
    dsimp only [μ]
    rw [Measure.restrict_map hm (hX.prod MeasurableSet.univ),hcyl,
      Measure.restrict_restrict (hX.preimage hW),Measure.map_map measurable_snd hm]
    change (P.restrict (W ⁻¹' X ∩ (B∩C))).map Z = _
    have hη : η X = P (W ⁻¹' X ∩ B) := by
      simp [η,Measure.map_apply hW hX,Measure.restrict_apply (hX.preimage hW)]
    rw [hη,mul_comm c]
    exact Mata2024.Bridges.switchHoldConditionalLaw S hS i j l hjl n X hX
  change μ = (c • η).prod ρ
  apply Measure.ext_prod
  intro X Y hX hY
  have E := congrArg (fun ν : Measure ℝ => ν Y) (slice X hX)
  rw [Measure.map_apply measurable_snd hY,Measure.restrict_apply (hY.preimage measurable_snd)] at E
  have hrect : Prod.snd ⁻¹' Y ∩ (X ×ˢ (univ : Set ℝ)) = X ×ˢ Y := by
    ext z
    simp [and_comm]
  rw [hrect,Measure.smul_apply,smul_eq_mul] at E
  rw [Measure.prod_prod,Measure.smul_apply,smul_eq_mul]
  exact E
