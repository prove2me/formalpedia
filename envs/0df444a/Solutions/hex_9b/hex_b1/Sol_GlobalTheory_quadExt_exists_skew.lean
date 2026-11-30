-- Prove2me | solution 1 for GlobalTheory.quadExt_exists_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:29:35.535051+00:00
-- url     : https://prove2.me/submissions/da9455c2-a133-460a-b1d4-ba5ab0fad036

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_7f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadBaseChangeIsFieldOrSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] E) (hr : Module.finrank F E = 2) (hσ : ∀ a, σ (σ a) = a) (hne : ∃ a, σ a ≠ a) :
    ∃ (δ : E) (d : F), d ≠ 0 ∧ δ * δ = algebraMap F E d ∧ σ δ = -δ ∧
      ∀ x : E, ∃ a b : F, x = algebraMap F E a + algebraMap F E b * δ := by
  obtain ⟨t, ht⟩ := hne
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  set δ := t - σ t with hδ
  have hδ0 : δ ≠ 0 := fun h => ht (sub_eq_zero.mp h).symm
  have hs : σ δ = -δ := by rw [hδ, map_sub, hσ]; ring
  have hli : LinearIndependent F ![(1 : E), δ] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h' := congrArg σ h
    rw [map_add, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, σ.commutes, σ.commutes, hs,
      map_one, map_zero, ← Algebra.smul_def, ← Algebra.smul_def, smul_neg] at h'
    have ha : (2 * a) • (1 : E) = 0 := by
      rw [two_mul, add_smul]; linear_combination h + h'
    have hb : (2 * b) • δ = 0 := by
      rw [two_mul, add_smul]; linear_combination h - h'
    rw [smul_eq_zero] at ha hb
    exact ⟨by simpa using ha, by simpa [hδ0] using hb⟩
  have hsp : ∀ x : E, ∃ a b : F, x = algebraMap F E a + algebraMap F E b * δ := by
    intro x
    let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp [hr])
    refine ⟨B.repr x 0, B.repr x 1, ?_⟩
    have h := B.sum_repr x
    rw [Fin.sum_univ_two] at h
    have h0 : B 0 = 1 := by simp [B]
    have h1 : B 1 = δ := by simp [B]
    rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one] at h
    exact h.symm
  obtain ⟨a, b, hab⟩ := hsp (δ * δ)
  have h' := congrArg σ hab
  simp only [map_add, map_mul, hs, AlgHom.commutes] at h'
  have hd : δ * δ = algebraMap F E a := by
    have h2 : (2 : E) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h2
    linear_combination hab + h'
  refine ⟨δ, a, ?_, hd, hs, hsp⟩
  rintro rfl
  simp [hδ0] at hd
end GlobalTheory
