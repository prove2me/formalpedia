-- Prove2me | solution 1 for Noba2021.Bridges.verificationFromFiniteHorizons
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:17:15.334918+00:00
-- url     : https://prove2.me/submissions/efc6d0d4-6c2f-48db-be9b-fbcee490750f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2e.hex_ce.Thm_Noba2021_Bridges_cashExhaustion
import Theorems.hex_54.hex_8c.Thm_Noba2021_Bridges_cashLimitOrder
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (q β x B w₀ : ℝ)
    (hq : 0 < q) (hβ : 0 ≤ β)
    (hfin : ∀ (π : Policy Ω), Admissible M q x π → ∀ T : ℝ≥0,
      let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t))
        ∂(pathMeasure (fun s => π.L s ω)) ∂P
      let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t))
        ∂(pathMeasure (fun s => π.R s ω)) ∂P
      (L : EReal) - (β : EReal)*(R : EReal) + ((Real.exp (-q*(T : ℝ))*w₀ : ℝ) : EReal)
        ≤ (B : EReal)) : optimalValue M q β x ≤ (B : EReal) := by
  unfold optimalValue
  apply iSup_le
  intro ⟨π,hπ⟩
  let L (n : ℕ) := ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ), ENNReal.ofReal (Real.exp (-q*t))
    ∂(pathMeasure (fun s => π.L s ω)) ∂P
  let R (n : ℕ) := ∫⁻ ω, ∫⁻ t in Icc 0 (n:ℝ), ENNReal.ofReal (Real.exp (-q*t))
    ∂(pathMeasure (fun s => π.R s ω)) ∂P
  have hm (t : ℝ≥0) : Measurable (π.L t) := (hπ.1.1 t).mono (F.le t) le_rfl
  have hLreg : ∀ᵐ ω ∂P, Monotone (fun t => π.L t ω) ∧ 0 ≤ π.L 0 ω ∧
      ∀ t, ContinuousWithinAt (fun s => π.L s ω) (Ici t) t := by
    filter_upwards [hπ.1.2.2] with ω ho
    exact ⟨ho.1,ho.2.2.1,ho.2.2.2.2.1⟩
  have hL : Tendsto L atTop (𝓝 (dividendNPV P q π)) :=
    Noba2021.Bridges.cashExhaustion π.L P hm hLreg q
  have hR (n : ℕ) : R n ≤ injectionNPV P q π := by
    unfold R injectionNPV discountedIntegral AvramDividend.BailOut.discountedIntegral
    exact lintegral_mono (fun _ => lintegral_mono' Measure.restrict_le_self le_rfl)
  have he : Tendsto (fun n : ℕ => Real.exp (-q*(n:ℝ))*w₀) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => q*(n:ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hq).2 tendsto_natCast_atTop_atTop
    have hex := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
    simpa only [Function.comp_def,neg_mul,zero_mul] using hex.mul_const w₀
  change (dividendNPV P q π : EReal) - (β : EReal)*(injectionNPV P q π : EReal) ≤ _
  refine Noba2021.Bridges.cashLimitOrder L R _ _ hL hR hπ.2.2 β B hβ _ he fun n => ?_
  simpa only [NNReal.coe_natCast] using hfin π hπ (n : ℝ≥0)
