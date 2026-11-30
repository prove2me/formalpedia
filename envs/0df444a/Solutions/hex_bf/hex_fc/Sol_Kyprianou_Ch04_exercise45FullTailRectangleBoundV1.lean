-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45FullTailRectangleBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:11:59.973372+00:00
-- url     : https://prove2.me/submissions/ad0d558b-0288-49eb-b224-f33f9c2845a0

import Theorems.hex_31.hex_92.Thm_Kyprianou_Ch04_exercise45FiniteTailRectangleBoundV1
import Theorems.hex_24.hex_d8.Thm_Kyprianou_Ch04_exercise45CountableTailCoverV1
import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set LevyStochCalc.Poisson
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- Extend the finite rectangle probability estimate along increasing countable prefixes. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν)
    (N : PoissonRandomMeasure.{0,0,0} P ν)
    (hZero : ∀ᵐ w ∂P, N.N w ({0} ×ˢ (univ : Set ℝ)) = 0) :
    let A : ℝ → NNReal → Ω → ℝ := fun e t w =>
      (∫ z in Icc (0:ℝ) (t:ℝ) ×ˢ {x : ℝ | e < |x| ∧ |x| < 1},
        z.2 ∂(N.N w)) - (t:ℝ)*∫ x in {x : ℝ | e < |x| ∧ |x| < 1}, x ∂ν
    ∀ (b : ℝ), 0 < b → b < 1 → ∀ (T : NNReal) (δ : ℝ), 0 < δ →
      P {w | ∃ a q : ℝ, 0 < a ∧ a < b ∧ 0 < q ∧ q < b ∧
        ∃ t ≤ T, δ ≤ |A a t w-A q t w|} ≤
        ENNReal.ofReal (16 * (T : ℝ) *
          (∫⁻ z in {z : ℝ | |z| ≤ b}, ENNReal.ofReal (z^2) ∂ν).toReal / (δ/4)^2) := by
  intro A b hb hb1 T δ hδ
  obtain ⟨r,s,hr,hs,hcover⟩ := Kyprianou.Ch04.exercise45CountableTailCoverV1
    P ν hν N hZero b hb hb1 T δ hδ
  let E (n : ℕ) : Set Ω := {w | ∃ i ≤ n, ∃ j ≤ n,
    δ/4 ≤ |A (r i) (s j) w-A b (s j) w|}
  have hm : Monotone E := by
    intro i j hij w hw
    obtain ⟨k,hk,l,hl,h⟩ := hw
    exact ⟨k,hk.trans hij,l,hl.trans hij,h⟩
  have hsub : ∀ᵐ w ∂P, w ∈ {w | ∃ a q : ℝ, 0 < a ∧ a < b ∧ 0 < q ∧ q < b ∧
      ∃ t ≤ T, δ ≤ |A a t w-A q t w|} → w ∈ ⋃ n, E n := by
    filter_upwards [hcover] with w hw h
    obtain ⟨i,j,hij⟩ := hw h
    exact mem_iUnion.mpr ⟨max i j,i,le_max_left _ _,j,le_max_right _ _,hij⟩
  have hmu : P {w | ∃ a q : ℝ, 0 < a ∧ a < b ∧ 0 < q ∧ q < b ∧
      ∃ t ≤ T, δ ≤ |A a t w-A q t w|} ≤ P (⋃ n, E n) := measure_mono_ae hsub
  refine hmu.trans ?_
  rw [hm.measure_iUnion]
  exact iSup_le fun n => Kyprianou.Ch04.exercise45FiniteTailRectangleBoundV1
    P ν hν N hZero b hb hb1 T (δ/4) (by positivity) r s n hr hs
