-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.ThetaBound.sq_norm_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:54:09.959865+00:00
-- url     : https://prove2.me/submissions/725e6ccc-1fbc-4e92-9d69-f37eae2507fd

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_e9.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GaussianSumOfCounting
import Definitions.hex_b2.hex_bb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCount

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.ThetaBound
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.SW.Core.ThetaBound
theorem _root_.solution {W : Type} [Fintype W] (x : W → ι → ℝ) :
    ‖x‖ ^ 2 ≤ ∑ w, ‖x w‖ ^ 2 := by
  have hs : 0 ≤ ∑ w, ‖x w‖ ^ 2 := Finset.sum_nonneg fun w _ => by positivity
  have : ‖x‖ ≤ Real.sqrt (∑ w, ‖x w‖ ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun w => Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun w => ‖x w‖ ^ 2) (fun w _ => by positivity) (Finset.mem_univ w)
  calc ‖x‖ ^ 2 ≤ Real.sqrt (∑ w, ‖x w‖ ^ 2) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt hs
end GlobalTheory.CompanionTheory.SW.Core.ThetaBound
