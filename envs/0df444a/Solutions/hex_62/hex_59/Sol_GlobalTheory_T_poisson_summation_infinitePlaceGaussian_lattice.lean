-- Prove2me | solution 1 for GlobalTheory.T.poisson_summation_infinitePlaceGaussian_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:33:02.322352+00:00
-- url     : https://prove2.me/submissions/d6581ef1-5985-4459-baad-f4d6a96df4d9

import Mathlib
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLattice
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_5a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLatticeStatement
import Theorems.hex_4e.hex_0e.Thm_GlobalTheory_FlagBase_poisson_gaussV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (j : ℕ) (L : Submodule ℤ (VecInf E j)) [DiscreteTopology L], IsZLattice ℝ L → Summable (fun x : L => gaussV E j x) ∧ Summable (fun y : dualAt E j L => gaussV E j y) ∧ ∑' x : L, gaussV E j x = (covAt E j L)⁻¹ * ∑' y : dualAt E j L, gaussV E j y ∧ ∫ x, gaussV E j x = 1 := by
  first | exact @GlobalTheory.FlagBase.poisson_gaussV | exact GlobalTheory.FlagBase.poisson_gaussV | (intros; apply GlobalTheory.FlagBase.poisson_gaussV <;> assumption)
end _root_.GlobalTheory.T
