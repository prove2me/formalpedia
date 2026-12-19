-- Prove2me | solution 1 for CVQKD.Channels.mixed_weighted_coordinate_identity
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:23.013776+00:00
-- url     : https://prove2.me/submissions/d0ca2f6b-0da0-406e-93b3-7377ce0c0004

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_f1.hex_86.Def_CVQKD_Channels_SourceConvergence
import Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_99.hex_dd.Thm_CVQKD_Parallel_SourceReplacement_density_change

noncomputable section

section
/-! Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger
CPTP maps into Bob and arbitrary complete separable Eve. All states and record
densities are the actual trace-class operators; no dilation is supplied. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem mixedPMDensity_change (n : ℕ) (p : Parameter) (N : BlockChannel n E) (z : Records n) :
    mixedPMDensity n p N z = p.val ^ (2 * n) •
      mixedModulationDensity n p N (recordPreparation n p z) := by
  simp only [mixedPMDensity, mixedModulationDensity, recordPreparation_apply,
    density_change, smul_smul, mul_assoc]

variable [SeparableSpace E]
end CVQKD.Channels
end

/-! Direct mixed-state prepare-and-measure bridge for whole-block Schrödinger
CPTP maps into Bob and arbitrary complete separable Eve. All states and record
densities are the actual trace-class operators; no dilation is supplied. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Channels
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Parallel.SourceReplacement CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [SeparableSpace E]
omit [SeparableSpace E]

theorem solution (n : ℕ) (p : Parameter) (N : BlockChannel n E)
    (w : Records n → ℝ) :
    (fun z => p.val ^ (2 * n) •
      (w ((recordPreparation n p).symm (recordPreparation n p z)) •
        mixedModulationDensity n p N (recordPreparation n p z))) =
      (fun z => w z • mixedPMDensity n p N z) := by
  funext z
  rw [(recordPreparation n p).symm_apply_apply, mixedPMDensity_change, smul_comm]
