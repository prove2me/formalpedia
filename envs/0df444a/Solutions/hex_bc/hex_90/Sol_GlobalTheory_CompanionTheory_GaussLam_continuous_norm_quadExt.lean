-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaussLam.continuous_norm_quadExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:30:26.733383+00:00
-- url     : https://prove2.me/submissions/04f0aba2-3e40-4991-a1f3-b1a1d821d53a

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_94.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraNorm
import Theorems.hex_71.hex_ae.Thm_GroundTheory_LocalField_continuous_algebraNorm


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam
namespace GlobalTheory.CompanionTheory.GaussLam
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)], Continuous (Algebra.norm F : E → F) := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ _
  exact GroundTheory.LocalField.continuous_algebraNorm F E
end GlobalTheory.CompanionTheory.GaussLam
