-- Prove2me | solution 1 for KLP2012.Bridges.regularizeRefractionSolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:31:34.382128+00:00
-- url     : https://prove2.me/submissions/9b04f635-a9fa-451b-b6f3-b46207a5181f

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory Set Filter ProbabilityTheory AvramDividend.Classical KLP2012
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (hcomplete : ∀ A : Set Ω,P A=0 → MeasurableSet[𝓕 0] A)
    (δ b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : RefractionSolution X δ b x U) :
    ∃ V : ℝ≥0 → Ω → ℝ, RefractedLevy2010.IsSolution X δ b x V ∧
      (∀ᵐ ω ∂P,∀ t : ℝ≥0,V t ω=U t ω) := by
  classical
  let S := {ω : Ω | ∀ t : ℝ≥0,
    U t ω=x+X.X t ω-δ*(∫ s in (0:ℝ)..(t:ℝ),if b < U s.toNNReal ω then (1:ℝ) else 0)}
  have hAS : ∀ᵐ ω ∂P,ω∈S := hU.2.2.2
  have hN : P Sᶜ=0 := by
    rw [ae_iff] at hAS
    exact hAS
  have hS0 : MeasurableSet[𝓕 0] S := (hcomplete Sᶜ hN).of_compl
  have hS : MeasurableSet S := 𝓕.le 0 _ hS0
  let V (t : ℝ≥0) (ω : Ω) := if ω∈S then U t ω else 0
  have hVe : ∀ᵐ ω ∂P,∀ t : ℝ≥0,V t ω=U t ω :=
    hAS.mono fun ω hω t=>if_pos hω
  refine ⟨V,⟨?_,⟨?_,?_,?_⟩,?_⟩,hVe⟩
  · intro t
    exact (hU.1 t).ite (𝓕.mono (show 0≤t from zero_le) _ hS0) measurable_const
  · exact hU.2.1.ite (hS.preimage measurable_snd) measurable_const
  · intro ω t
    by_cases h : ω∈S
    · simpa only [V,if_pos h] using hU.2.2.1 ω t
    · simpa only [V,if_neg h] using (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ≥0=>(0:ℝ)) (Ici t) t)
  · intro ω t ht
    by_cases h : ω∈S
    · let f (s : ℝ) := if b<U s.toNNReal ω then (1:ℝ) else 0
      have hm : Measurable f := measurable_const.ite
        (measurableSet_lt measurable_const
          (hU.2.1.comp (measurable_real_toNNReal.prodMk measurable_const))) measurable_const
      have hi (a d : ℝ) : IntervalIntegrable f volume a d := by
        rw [intervalIntegrable_iff]
        haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a d)) :=
          ⟨by simpa only [Measure.restrict_apply_univ,uIoc] using (measure_Ioc_lt_top (a := min a d) (b := max a d) (μ := volume))⟩
        apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
        exact Eventually.of_forall fun z=>by dsimp only [f]; split <;> simp
      let C (s : ℝ≥0) := ∫ r in (0:ℝ)..(s:ℝ),f r
      have hC : Continuous C := (intervalIntegral.continuous_primitive hi 0).comp NNReal.continuous_coe
      obtain ⟨l,hl⟩ := X.leftLim ω t ht
      refine ⟨x+l-δ*C t,?_⟩
      have hZ : (fun s=>V s ω)=fun s=>x+X.X s ω-δ*C s := by
        funext s; rw [show V s ω=U s ω from if_pos h]; exact h s
      rw [hZ]
      exact (tendsto_const_nhds.add hl).sub (hC.continuousAt.continuousWithinAt.tendsto.const_mul δ)
    · exact ⟨0,by simp only [V,if_neg h];exact tendsto_const_nhds⟩
  · filter_upwards [hAS] with ω hω
    intro t
    rw [show V t ω=U t ω from if_pos hω]
    simpa only [V,if_pos hω] using hω t
