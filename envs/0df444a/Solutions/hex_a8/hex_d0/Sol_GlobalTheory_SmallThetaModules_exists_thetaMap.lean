-- Prove2me | solution 1 for GlobalTheory.SmallThetaModules.exists_thetaMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:59:49.061182+00:00
-- url     : https://prove2.me/submissions/df0386f9-b170-48d6-be3e-a2950482f59e

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaXNonemptyProvisional
import Definitions.hex_64.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotForallNonemptyLocP
import Theorems.hex_0a.hex_6e.Thm_GlobalTheory_SmallThetaModules_isThetaMap_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.KudlaSiegelWeil
open GlobalTheory GlobalTheory.SmallThetaModules
variable {D : D7} {X : ThetaX D}
namespace GlobalTheory.SmallThetaModules
theorem _root_.solution (L : LocW D X) (V W : HS D) (χ₁ χ₂ : X.Chr) (v : Pl D) {N : Type} [AddCommGroup N]
    [Module ℂ N] (σ : Representation ℂ (L.Hloc W v) N) (y : N) :
    ∃ p : L.SchL V W v →ₗ[ℂ] N, IsThetaMap L V W χ₁ χ₂ v σ p ∧
      ((∃ f, f ≠ 0 ∧ IsThetaMap L V W χ₁ χ₂ v σ f) → p ≠ 0) ∧
      ((∃ f, f ≠ 0 ∧ IsThetaMap L V W χ₁ χ₂ v σ f ∧ f (L.vac V W v) = y) → p (L.vac V W v) = y) := by
  by_cases h : ∃ f, f ≠ 0 ∧ IsThetaMap L V W χ₁ χ₂ v σ f ∧ f (L.vac V W v) = y
  · obtain ⟨f, h0, h1, h2⟩ := h
    exact ⟨f, h1, fun _ => h0, fun _ => h2⟩
  · by_cases h' : ∃ f, f ≠ 0 ∧ IsThetaMap L V W χ₁ χ₂ v σ f
    · obtain ⟨f, h0, h1⟩ := h'
      exact ⟨f, h1, fun _ => h0, fun k => absurd k h⟩
    · exact ⟨0, isThetaMap_zero L V W χ₁ χ₂ v σ, fun k => absurd k h', fun k => absurd k h⟩
end GlobalTheory.SmallThetaModules
