-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormSB.comp_norm_mem_schwartzBruhat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:29.671826+00:00
-- url     : https://prove2.me/submissions/beb55326-974e-46c8-8b0f-47aea6ec8341

import Mathlib
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_b8.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzNormFormPullback
import Theorems.hex_16.hex_60.Thm_GlobalTheory_CompanionTheory_NormSB_continuous_norm_quadratic
import Theorems.hex_24.hex_f5.Thm_GlobalTheory_CompanionTheory_NormSB_mem_valBall_of_norm_mem
import Theorems.hex_8b.hex_66.Thm_GroundTheory_LocalField_exists_invariant_of_mem_schwartzBruhat
import Theorems.hex_7a.hex_0b.Thm_GroundTheory_LocalField_mem_schwartzBruhat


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
namespace GlobalTheory.CompanionTheory.NormSB
theorem _root_.solution :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (f : F → ℂ), f ∈ schwartzBruhat F → (fun x : E => f (Algebra.norm F x)) ∈ schwartzBruhat E := by
  intro F _ _ _ _ _ _ E _ _ _ _ _ _ _ _ _ _ _ f hf
  obtain ⟨-, M, -, hM⟩ := exists_invariant_of_mem_schwartzBruhat hf
  refine mem_schwartzBruhat.2 ⟨hf.1.comp_continuous (GlobalTheory.CompanionTheory.NormSB.continuous_norm_quadratic F E),
    HasCompactSupport.intro (isCompact_valBall (-|M|)) fun x hx => ?_⟩
  by_contra hne
  exact hx (GlobalTheory.CompanionTheory.NormSB.mem_valBall_of_norm_mem F E (hM _ hne))
end GlobalTheory.CompanionTheory.NormSB
