-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_subsingleton_H_one_of_equiv_7a66210423b3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:20.937333+00:00
-- url     : https://prove2.me/submissions/c04d13f0-fde8-4c55-ad56-f8d675ad598e

import Mathlib
import Definitions.hex_1d.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_StepTwoPieceSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_94.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepTwoPiece
import Theorems.hex_6a.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepTwo_Piece_subsingleton_H_one_iff_bd9657ee5527

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u v w
open GroundTheory.Heights₂.Heights.Kleiman.StepTwo GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
variable {n : ℕ} {U : Finset (Fin n)} {R : Type*} [CommRing R]
namespace GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
theorem _root_.solution {G G' : Cell U → Type*} [∀ I, AddCommGroup (G I)]
    [∀ I, Module R (G I)] [∀ I, AddCommGroup (G' I)] [∀ I, Module R (G' I)]
    {ρ : ∀ I J : Cell U, I.1 ⊆ J.1 → G I →ₗ[R] G J} {ρ' : ∀ I J : Cell U, I.1 ⊆ J.1 → G' I →ₗ[R] G' J}
    (φ : ∀ I, G I ≃ₗ[R] G' I) (hφ : ∀ I J h m, φ J (ρ I J h m) = ρ' I J h (φ I m))
    (hG : Subsingleton (Cech.H G ρ 1)) : Subsingleton (Cech.H G' ρ' 1) := by
  rw [subsingleton_H_one_iff] at hG ⊢
  intro z hz
  let ψ : ∀ I, G' I →ₗ[R] G I := fun I => ((φ I).symm : G' I →ₗ[R] G I)
  let χ : ∀ I, G I →ₗ[R] G' I := fun I => ((φ I) : G I →ₗ[R] G' I)
  have hψ : ∀ I J h m, ψ J (ρ' I J h m) = ρ I J h (ψ I m) := by
    intro I J h m
    apply (φ J).injective
    change φ J ((φ J).symm (ρ' I J h m)) = φ J (ρ I J h ((φ I).symm m))
    rw [hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hχ : ∀ I J h m, χ J (ρ I J h m) = ρ' I J h (χ I m) := hφ
  obtain ⟨w, hw⟩ := hG (Cech.mapC ψ 1 z) (by rw [← Cech.mapC_d ψ hψ 1 z, hz, map_zero])
  refine ⟨Cech.mapC χ 0 w, ?_⟩
  rw [← Cech.mapC_d χ hχ 0 w, hw]
  funext I
  change φ I.1 ((φ I.1).symm (z I)) = z I
  exact LinearEquiv.apply_symm_apply _ _
end GroundTheory.Heights₂.Heights.Kleiman.StepTwo.Piece
