-- Prove2me | solution 1 for GlobalTheory.T.exists_traceZero_localNorm_mul_integralUnit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:43:28.730252+00:00
-- url     : https://prove2.me/submissions/e4dfa063-7942-4e3c-8b5c-f7f9197640be

import Mathlib
import Definitions.hex_fe.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTraceZeroLocalNormMulIntegralUnit
import Definitions.hex_c3.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HalfData
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_fe.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTraceZeroLocalNormMulIntegralUnitStatement
import Theorems.hex_a8.hex_a2.Thm_GlobalTheory_StdUnn_SkewNorm_exists_skew_norm_mul_unit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ComplexConjugate TensorProduct ContDiff
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.Core.Rk.SWLaw GlobalTheory.Core.Rk.SW GlobalTheory.StdUnn
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, ∃ μ : D.host.E, IsSkew μ ∧ ∃ u ε : (AE D)ˣ, (ε : AE D) * u * cA D u = incA D μ ∧ IntA (ε : AE D) ∧ IntA ((ε⁻¹ : (AE D)ˣ) : AE D) := by
  first | exact @GlobalTheory.StdUnn.SkewNorm.exists_skew_norm_mul_unit | exact GlobalTheory.StdUnn.SkewNorm.exists_skew_norm_mul_unit | (intros; apply GlobalTheory.StdUnn.SkewNorm.exists_skew_norm_mul_unit <;> assumption)
