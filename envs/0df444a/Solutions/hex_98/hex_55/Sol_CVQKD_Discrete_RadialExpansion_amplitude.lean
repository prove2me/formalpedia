-- Prove2me | solution 1 for CVQKD.Discrete.RadialExpansion.amplitude
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:46:44.352571+00:00
-- url     : https://prove2.me/submissions/0219260f-9c06-40c5-99e6-079b99388619

import Definitions.hex_4a.hex_9d.Def_CVQKD_Discrete_Radial_Duplicates
import Definitions.hex_7a.hex_b2.Def_CVQKD_Discrete_Radial_Lift
import Definitions.hex_d0.hex_07.Def_CVQKD_Discrete_Radial_Matrix
import Definitions.hex_36.hex_8a.Def_CVQKD_Discrete_Radial_Shift
import Definitions.hex_ac.hex_86.Def_CVQKD_Discrete_Radial_Units
import Definitions.hex_46.hex_ae.Def_CVQKD_Discrete_Recovery_Instrument
import Definitions.hex_c6.hex_ce.Def_CVQKD_Discrete_Synthesis_Contraction
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_49.hex_b2.Thm_CVQKD_Operator_isFiniteMeasure_truncatedMeasure

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
variable {K q : ℕ} {η : ℝ}
variable {g : ArrayCoeff K q} {ψ : Joint n (CanonicalCopy n)}
open CVQKD.Discrete.RadialExpansion

theorem solution (h : RadialExpansion n η g ψ) (h1 : η < 1) :
    Integrable (radialAmplitude g) (truncatedMeasure n η) := by
  have := isFiniteMeasure_truncatedMeasure n h1
  have hm : AEStronglyMeasurable (radialAmplitude g) (truncatedMeasure n η) :=
    (Complex.continuous_ofReal.comp Real.continuous_sqrt).comp_aestronglyMeasurable
      h.energy.aestronglyMeasurable
  have hp : MemLp (radialAmplitude g) 2 (truncatedMeasure n η) := by
    rw [memLp_two_iff_integrable_sq_norm hm]
    simp_rw [radialAmplitude_sq]
    exact h.energy
  exact hp.integrable (by norm_num)
