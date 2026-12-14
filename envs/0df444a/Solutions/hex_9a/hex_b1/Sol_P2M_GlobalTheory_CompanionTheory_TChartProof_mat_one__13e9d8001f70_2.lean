-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_TChartProof_mat_one__13e9d8001f70
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:34:17.293586+00:00
-- url     : https://prove2.me/submissions/6a522c49-162f-4955-acfc-c7a160e31e06

import Mathlib
import Definitions.hex_74.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_EisensteinChartSplitting_TChartSplit
import Definitions.hex_b4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousStandardUnitaryChartAndSymmStatement
import Definitions.hex_49.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsStandardUnitaryChartDoubledSpaceStatement
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIffStatement
import Definitions.hex_af.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemDoublingSiegelParabolicIffChartMemSiegelUnnStatement
import Definitions.hex_17.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartSiegelLeviDetEqStatement
import Definitions.hex_cd.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSiegelParabolicConjDoubledCompactStatement
import Definitions.hex_f0.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartSectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ResidueKilled.Tr
open scoped NNReal Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TChartProof
open Matrix
theorem solution {D : D7} {n : ℕ} : mat (1 : G D n) = 1 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
