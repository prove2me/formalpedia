-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerSmooth.sSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:40.370483+00:00
-- url     : https://prove2.me/submissions/b8c55c42-0e16-4c59-9fe3-437198111043

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_3c.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothOfTranslationLaw
import Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
import Theorems.hex_76.hex_19.Thm_GlobalTheory_CompanionTheory_WhittakerSmooth_whittaker_invariant_under_fixing_subgroup
import Theorems.hex_29.hex_c9.Thm_GlobalTheory_CompanionTheory_GodementFix_exists_congruence_fix
import Theorems.hex_a3.hex_00.Thm_GroundTheory_Global_Modulus_isOpen_congruenceSubgroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.WhittakerSmooth
theorem _root_.solution : Ad3.SchwartzSpaceL2.SSmooth := by
  intro F _ _ _ _ _ _ ψ _ μ₁ μ₂ _ hμ₂ φ hφ
  obtain ⟨m, hm⟩ := GlobalTheory.CompanionTheory.GodementFix.exists_congruence_fix hμ₂.1 hφ
  refine ⟨⟨GLnLocal.congruenceSubgroup F 2 m, GLnLocal.isOpen_congruenceSubgroup F 2 m⟩,
    fun g u hu ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hm u hu
  exact whittaker_invariant_under_fixing_subgroup ψ μ₁ μ₂ φ u h1 h2 (h3 _) g
end GlobalTheory.CompanionTheory.WhittakerSmooth
