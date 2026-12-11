-- Prove2me | solution 1 for Mata2024.Bridges.exitOccupationAtExpClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:49:23.599429+00:00
-- url     : https://prove2.me/submissions/2f29309d-6543-4c96-b7f2-f2104bd7cd71

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
import Theorems.hex_37.hex_51.Thm_Mata2024_Bridges_exponentialProductOccupationAtRate
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q b x : ℝ) (hq : 0<q) (f : ℝ→ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ a,‖f a‖≤C) (V : Ω×ℝ→ℝ) (hmV : Measurable V)
    (hV : ∀ᵐ ω ∂P, ∀ t,V (ω,t)=M.X t.toNNReal ω) :
    let T (ω : Ω) : ℝ≥0∞ := min (firstAbove (fun t w => x+M.X t w) b ω)
      (firstBelow (fun t w => x+M.X t w) 0 ω)
    let m (z : Ω×ℝ) := if (z.2.toNNReal:ℝ≥0∞)<T z.1 then (1:ℝ) else 0
    (∫ z,m z*f (x+V z) ∂P.prod (expMeasure q)) = q*exitOccupation M q b x f := by
  dsimp only
  let μ := P.prod (expMeasure q)
  letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let A (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let T (ω : Ω) : ℝ≥0∞ := min (firstAbove A b ω) (firstBelow A 0 ω)
  let m (z : Ω×ℝ) := if (z.2.toNNReal:ℝ≥0∞)<T z.1 then (1:ℝ) else 0
  let G (z : Ω×ℝ) := m z*f (x+V z)
  have hC₀ : 0≤C := (norm_nonneg (f 0)).trans (hC 0)
  have H := Mata2024.Bridges.shiftedFirstPassagesMeasurable M b x
  have hmT : Measurable T := H.1.min H.2
  have hme : Measurable (fun z : Ω×ℝ => (z.2.toNNReal:ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
  have hmm : Measurable m := Measurable.ite (measurableSet_lt hme (hmT.comp measurable_fst))
    measurable_const measurable_const
  have hmG : Measurable G := hmm.mul (hf.comp (measurable_const.add hmV))
  have hi : Integrable G μ := Integrable.of_bound hmG.aestronglyMeasurable C (ae_of_all _ (fun z => by
    dsimp only [G,m]
    split <;> simp only [one_mul,zero_mul,norm_zero,hC,hC₀]))
  have H₀ := Mata2024.Bridges.exponentialProductOccupationAtRate P q hq G hmG hi
  change (∫ z,G z ∂μ)=_
  rw [H₀]
  congr 1
  unfold exitOccupation occupation
  apply integral_congr_ae
  filter_upwards [hV] with ω ho
  apply setIntegral_congr_fun measurableSet_Ici
  intro t _
  dsimp only [G,m]
  have he (ω : Ω) : T ω = min (firstAbove A b ω) (firstBelow A 0 ω) := rfl
  by_cases ht : (t.toNNReal:ℝ≥0∞)<T ω
  · rw [if_pos ht,one_mul,ho t]
    have ht' : (t.toNNReal:WithTop ℝ≥0) < min (firstAbove A b ω) (firstBelow A 0 ω) := ht
    rw [if_pos ht']
  · rw [if_neg ht,zero_mul,mul_zero]
    have ht' : ¬ (t.toNNReal:WithTop ℝ≥0) < min (firstAbove A b ω) (firstBelow A 0 ω) := ht
    rw [if_neg ht']
