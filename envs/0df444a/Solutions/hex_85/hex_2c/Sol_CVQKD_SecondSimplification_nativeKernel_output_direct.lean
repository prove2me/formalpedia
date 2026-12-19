-- Prove2me | solution 1 for CVQKD.SecondSimplification.nativeKernel_output_direct
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:33.828134+00:00
-- url     : https://prove2.me/submissions/64026cef-2a81-4b5c-8d1b-2eecb493ea55

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_8f.hex_d0.Def_CVQKD_Channels_PM_GaussExt
import Definitions.hex_6a.hex_fe.Def_CVQKD_Channels_Protocol
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_cc.hex_87.Def_CVQKD_SecondSimplification_SourceLimit
import Definitions.hex_f6.hex_26.Def_CVQKD_SecondSimplification_SourcePM
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_69.hex_9b.Thm_CVQKD_Channels_mixed_weighted_coordinate_identity
import Theorems.hex_f3.hex_82.Thm_CVQKD_Parallel_SourceReplacement_densityIntegral_transport
import Theorems.hex_75.hex_95.Thm_CVQKD_Parallel_SourceReplacement_recordPreparation_map_volume

noncomputable section

/-! Actual native prepare-and-measure consumers of the trace-norm source
limit. The physical channel, preparation law, retained records and final output
definitions are unchanged. The old source-series compatibility bridge is not
used to derive the replacement source or native output identities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate Classical Topology
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Channels CVQKD.Fock CVQKD.Purification CVQKD.Parallel.SourceReplacement CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Security CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
omit [SeparableSpace E]

theorem solution {n : ℕ} {I : Type*} [Fintype I] (p : Parameter)
    (N : BlockChannel n E) (K : FiniteClassicalKernel (Records n) I) :
    (nativeKernel p K).mapDensity (mixedModulationDensity n p N) (recordMeasure n) =
      K.mapDensity (mixedPMDensity n p N) (recordMeasure n) := by
  funext i
  change densityIntegral (fun z => K.weight i ((recordPreparation n p).symm z) •
    mixedModulationDensity n p N z) (recordMeasure n) =
    densityIntegral (fun z => K.weight i z • mixedPMDensity n p N z) (recordMeasure n)
  calc
    _ = densityIntegral (fun z => p.val ^ (2 * n) •
        (K.weight i ((recordPreparation n p).symm (recordPreparation n p z)) •
          mixedModulationDensity n p N (recordPreparation n p z))) (recordMeasure n) :=
      (densityIntegral_transport (E := E) (c := p.val ^ (2 * n)) (recordPreparation n p)
        (recordMeasure n) (recordMeasure n) (pow_pos p.pos _) (recordPreparation_map_volume n p)
        (fun z => K.weight i ((recordPreparation n p).symm z) • mixedModulationDensity n p N z)).symm
    _ = _ := congrArg (fun f => densityIntegral f (recordMeasure n))
      (mixed_weighted_coordinate_identity n p N (K.weight i))
