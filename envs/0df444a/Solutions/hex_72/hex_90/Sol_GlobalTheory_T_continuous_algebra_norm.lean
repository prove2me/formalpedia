-- Prove2me | solution 1 for GlobalTheory.T.continuous_algebra_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:36:15.542299+00:00
-- url     : https://prove2.me/submissions/871a6a5a-6d21-40ff-8965-10fe7d148665

import Mathlib
import Definitions.hex_94.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraNorm
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_2e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraNormStatement
import Theorems.hex_bc.hex_90.Thm_GlobalTheory_CompanionTheory_GaussLam_continuous_norm_quadExt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)], Continuous (Algebra.norm F : E → F) := by
  first | exact @GlobalTheory.CompanionTheory.GaussLam.continuous_norm_quadExt | exact GlobalTheory.CompanionTheory.GaussLam.continuous_norm_quadExt | (intros; apply GlobalTheory.CompanionTheory.GaussLam.continuous_norm_quadExt <;> assumption)
end _root_.GlobalTheory.T
