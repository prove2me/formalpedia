-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaussLam.Left.fts_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:33:35.526586+00:00
-- url     : https://prove2.me/submissions/197eee50-005d-4e09-8ca2-2468d1e5f387

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_a4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquare
import Theorems.hex_54.hex_73.Thm_GlobalTheory_CompanionTheory_GaussLam_Left_continuous_gal
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_aa.hex_65.Thm_GroundTheory_LocalField_localFourier_mem_schwartzBruhat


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaussLam GlobalTheory.CompanionTheory.GaussLam.Left
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
namespace GlobalTheory.CompanionTheory.GaussLam.Left
theorem _root_.solution [MeasurableSpace E] [BorelSpace E] {ψ : AddChar E Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (μ : Measure E) [μ.IsAddHaarMeasure] (σ : E ≃ₐ[F] E) {Φ : E → ℂ} (hΦ : Φ ∈ schwartzBruhat E) :
    (fun u => localFourier μ ψ Φ (σ u)) ∈ schwartzBruhat E := by
  have h := localFourier_mem_schwartzBruhat μ hψ hψ1 hΦ
  let e : E ≃ₜ E := ⟨σ.toEquiv, continuous_gal σ, continuous_gal σ.symm⟩
  exact ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph e⟩
end GlobalTheory.CompanionTheory.GaussLam.Left
