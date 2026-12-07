-- Prove2me | solution 1 for GlobalTheory.T.weil_gauss_constant_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:43:41.481481+00:00
-- url     : https://prove2.me/submissions/f4042dab-f25d-432b-8895-65faa87b81df

import Mathlib
import Definitions.hex_23.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOne
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_1f.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantNormOneStatement
import Theorems.hex_32.hex_c0.Thm_GlobalTheory_CompanionTheory_GaussLam_Right_avg_fubini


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
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (χ : AddChar F Circle), Continuous χ → χ ≠ 1 → ∀ η : Fˣ →* ℂˣ, Continuous η → (∀ a : Fˣ, ((η a : ℂˣ) : ℂ) = nsg E (a : F)) → ∀ Φ ∈ SBE E, ∀ g : F → ℂ, g ∈ schwartzBruhat F → g 0 = 0 → ∫ a, g a * (nsg E a * (((modulus a : ℝ)⁻¹ : ℝ) : ℂ) * ∫ z, (χ (-(Algebra.norm F z) / a) : ℂ) * Φ z ∂muE E χ) ∂selfDualMeasure χ = ∫ z, Φ z * GlobalTheory.CompanionTheory.GaussLam.hAvg E χ g (Algebra.norm F z) ∂muE E χ := by
  first | exact @GlobalTheory.CompanionTheory.GaussLam.Right.avg_fubini | exact GlobalTheory.CompanionTheory.GaussLam.Right.avg_fubini | (intros; apply GlobalTheory.CompanionTheory.GaussLam.Right.avg_fubini <;> assumption)
end _root_.GlobalTheory.T
