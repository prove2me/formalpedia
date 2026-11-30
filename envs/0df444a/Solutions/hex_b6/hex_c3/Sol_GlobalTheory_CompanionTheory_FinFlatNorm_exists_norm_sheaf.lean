-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinFlatNorm.exists_norm_sheaf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:30:45.789008+00:00
-- url     : https://prove2.me/submissions/3e496e4b-67d1-4e6f-9684-adb592444884

import Mathlib
import Definitions.hex_86.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFlatLocallyFreeAffine
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormMapRestrictionCompatible
import Theorems.hex_32.hex_3b.Thm_GlobalTheory_CompanionTheory_FinFlatNorm_resG_normFun
import Theorems.hex_12.hex_02.Thm_GlobalTheory_CompanionTheory_FinFlatNorm_mem_basicOpen_normFun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory.CompanionTheory.FinFlatNorm
namespace GlobalTheory.CompanionTheory.FinFlatNorm
theorem _root_.solution : ∀ {X Y : Scheme.{0}} (q : X ⟶ Y), IsFinite q → Flat q → LocallyOfFinitePresentation q → ∃ N : ∀ V : Y.Opens, Γ(X, q ⁻¹ᵁ V) →* Γ(Y, V), (∀ (V W : Y.Opens) (h : W ≤ V) (a : Γ(X, q ⁻¹ᵁ V)), (Y.presheaf.map (homOfLE h).op).hom (N V a) = N W ((X.presheaf.map (homOfLE (show q ⁻¹ᵁ W ≤ q ⁻¹ᵁ V from fun _ hx => h hx)).op).hom a)) ∧ ∀ (V : Y.Opens) (a : Γ(X, q ⁻¹ᵁ V)) (y : Y), y ∈ V → (y ∈ Y.basicOpen (N V a) ↔ ∀ x : X, q x = y → x ∈ X.basicOpen a) := by
  intro X Y q h1 h2 h3
  exact ⟨normFun q, fun V W h a => resG_normFun q h a, fun V a y hy => mem_basicOpen_normFun q a hy⟩
end GlobalTheory.CompanionTheory.FinFlatNorm
