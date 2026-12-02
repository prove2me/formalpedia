-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate.rotate_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T17:37:21.500993+00:00
-- url     : https://prove2.me/submissions/1700bd91-4074-429d-803a-43c77ea6a3fb

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_b0.hex_b7.Def_GroundTheory_HeightsAndTheta_Theta_CMDatum
import Definitions.hex_4d.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTranslatedRiemannLattice
import Theorems.hex_8d.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Rotate_inv_preserves
import Theorems.hex_13.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Rotate_isAdapted_rot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]
variable {F : UnivFam E Ψ j j' n g Λ} (C : LatEmb F)
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type)
    [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ) (C : LatEmb F) (R : RiemLat E g Λ)
    (a ai : Ψ → Matrix (Fin (j + j')) (Fin (j + j')) ℂ) (hform : R.form = F.form) (hone : ∀ τ, a τ * ai τ = 1)
    (ha : ∀ τ, (a τ)ᴴ * C.gr τ * a τ = C.gr τ) :
    ∃ R' : RiemLat E g Λ, R'.form = R.form ∧ R'.B = R.B ∧ (∀ x, R'.P x = C.perExt R fun τ => ai τ *ᵥ C.vec x τ) ∧
      ∀ A, C.IsAdapted R A → C.IsAdapted R' fun τ => a τ * A τ := by
  have h : ∀ x, (rot C R ai hform fun τ => inv_preserves (hone τ) (ha τ)).P x = C.perExt R (rotL ai (C.vec x)) :=
    fun _ => rfl
  exact ⟨rot C R ai hform fun τ => inv_preserves (hone τ) (ha τ), rfl, rfl, h, fun A hA => isAdapted_rot C hone ha h hA⟩
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Rotate
