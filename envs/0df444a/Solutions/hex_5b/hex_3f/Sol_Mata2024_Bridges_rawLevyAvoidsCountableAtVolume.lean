-- Prove2me | solution 1 for Mata2024.Bridges.rawLevyAvoidsCountableAtVolume
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:52:35.066805+00:00
-- url     : https://prove2.me/submissions/e6c53321-cac9-4fc2-aed3-764b39004bc4

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_cf.hex_82.Thm_Mata2024_Bridges_baseLevyNotCompoundPoisson
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    :
    let μ := P.prod (volume.restrict (Ici (0:ℝ)))
    ∃ V : Ω×ℝ→ℝ, Measurable V ∧ (∀ᵐ ω ∂P, ∀ t,V (ω,t)=M.X t.toNNReal ω) ∧
      ∀ A : Set ℝ, A.Countable → ∀ᵐ z ∂μ, V z ∉ A := by
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let μ : Measure ℝ := volume.restrict (Ici 0)
  have hn := Mata2024.Bridges.baseLevyNotCompoundPoisson M hM
  obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  refine ⟨V,hmV,hV,?_⟩
  intro A hc
  have hFixed (a : ℝ) : ∀ᵐ z ∂(P.prod μ), V z≠a := by
    have H := Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P M.X
      (Noba2021.Bridges.realLevyLawAdapter N) hn a
    have hμ : μ = volume.restrict (Ioi (0:ℝ)) := by
      exact (restrict_Ioi_eq_restrict_Ici (μ := volume)).symm
    have hL : ∀ᵐ t ∂μ, ∀ᵐ ω ∂P,V (ω,t)≠a := by
      rw [hμ]
      filter_upwards [H] with t ht
      have hh : ∀ᵐ ω ∂P, M.X t.toNNReal ω ≠ a := measure_eq_zero_iff_ae_notMem.mp ht
      filter_upwards [hV,hh] with ω ho h
      rw [ho t]
      exact h
    have hm : MeasurableSet {z : Ω×ℝ | V z≠a} :=
      (measurableSet_eq_fun hmV measurable_const).compl
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hL)
  letI : Countable A := hc.to_subtype
  have h : ∀ᵐ z ∂(P.prod μ), ∀ a : A, V z ≠ (a:ℝ) :=
    ae_all_iff.mpr (fun a : A => hFixed a)
  exact h.mono (fun z hz hin => hz ⟨V z,hin⟩ rfl)
