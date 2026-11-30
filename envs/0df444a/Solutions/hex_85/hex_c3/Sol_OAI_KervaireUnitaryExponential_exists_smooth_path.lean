-- Prove2me | solution 1 for OAI.KervaireUnitaryExponential.exists_smooth_path
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T19:47:19.977861+00:00
-- url     : https://prove2.me/submissions/98828127-4b52-41a8-bfc6-d32c4d8d2373

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace
import Definitions.hex_7b.hex_3a.Def_OAI_GroupTheory_Kervaire_MatrixShifts
import Definitions.hex_c0.hex_74.Def_OAI_GroupTheory_Kervaire_WeightedCycles
import Definitions.hex_51.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseFaithfulness
import Definitions.hex_16.hex_e5.Def_OAI_GroupTheory_Kervaire_PhaseDimension
import Definitions.hex_2e.hex_80.Def_OAI_GroupTheory_Kervaire_MixingOperators
import Definitions.hex_2b.hex_d8.Def_OAI_GroupTheory_Kervaire_HaarCurrents
import Definitions.hex_1a.hex_d8.Def_OAI_GroupTheory_Kervaire_CurrentPullback
import Definitions.hex_9d.hex_75.Def_OAI_GroupTheory_Kervaire_IncidenceSpaces
import Definitions.hex_d1.hex_23.Def_OAI_GroupTheory_Kervaire_IncidenceTangent
import Definitions.hex_c5.hex_1a.Def_OAI_GroupTheory_Kervaire_UnitaryHomotopy
import Definitions.hex_b3.hex_c0.Def_OAI_GroupTheory_Kervaire_IncidenceDegree

open OAI OAI.KervaireUnitaryExponential
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open scoped ComplexOrder
open MeasureTheory Measure Set Filter
open scoped Topology
open MeasureTheory ContinuousAlternatingMap Set VectorField
open scoped Topology ContDiff
open ContinuousAlternatingMap
open scoped ContDiff
open MeasureTheory NormedSpace
open scoped ContDiff
open Module Set ContinuousAlternatingMap
open Matrix Module
open scoped ContDiff Matrix.Norms.L2Operator
open scoped ComplexOrder
open scoped ContDiff
open NormedSpace Complex
open scoped ContDiff Matrix.Norms.L2Operator
attribute [local instance] OAI.KervaireUnitaryExponential.instNormedAlgebraRat_oAI
variable {A : Type*} [CStarAlgebra A]
theorem kue_skew_log {A : Type*} [CStarAlgebra A] (u : unitary A) (hfin : (spectrum ℂ (u : A)).Finite) :
    ∃ a : A, star a = -a ∧ NormedSpace.exp a = (u : A) := by
  have hn : IsStarNormal (u : A) := isStarNormal_of_mem_unitary u.2
  have hcirc := spectrum.subset_circle_of_unitary (𝕜 := ℂ) u.2
  have hcont : ∀ g : ℂ → ℂ, ContinuousOn g (spectrum ℂ (u : A)) := by
    intro g
    have : DiscreteTopology (spectrum ℂ (u : A)) := by
      haveI := hfin.to_subtype; infer_instance
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_of_discreteTopology
  refine ⟨cfc Complex.log (u : A), ?_, ?_⟩
  · rw [← cfc_star, ← cfc_neg]
    apply cfc_congr
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hcirc hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz1
    simp only [Complex.star_def]
    apply Complex.ext
    · simp [Complex.log_re, hz1]
    · simp [Complex.log_im]
  · have hcfc : IsStarNormal (cfc Complex.log (u : A)) := cfc_predicate _ _
    rw [← CFC.complex_exp_eq_normedSpace_exp (a := cfc Complex.log (u : A)),
      ← cfc_comp Complex.exp Complex.log (u : A) (hf := hcont _)]
    conv_rhs => rw [← cfc_id ℂ (u : A)]
    apply cfc_congr
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hcirc hz
    have hz0 : z ≠ 0 := by intro h; simp [h] at hz1
    simp [Complex.exp_log hz0]

theorem solution (u : unitary A) (hfin : (spectrum ℂ (u : A)).Finite) :
    ∃ p : ℝ → A, ContDiff ℝ ∞ p ∧ p 0 = 1 ∧ p 1 = (u : A) ∧
      ∀ t, p t ∈ unitary A := by
  obtain ⟨a, ha, he⟩ := kue_skew_log u hfin
  have hska : a ∈ skewAdjoint A := by rw [skewAdjoint.mem_iff]; exact ha
  have hexp : ContDiff ℝ ∞ (fun x : A => NormedSpace.exp x) :=
    contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  refine ⟨fun t : ℝ => NormedSpace.exp (t • a), ?_, ?_, ?_, ?_⟩
  · exact hexp.comp (contDiff_id.smul contDiff_const)
  · simp
  · simpa using he
  · intro t
    exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hska)

