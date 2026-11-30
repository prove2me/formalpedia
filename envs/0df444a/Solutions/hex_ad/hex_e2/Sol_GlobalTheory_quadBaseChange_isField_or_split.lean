-- Prove2me | solution 1 for GlobalTheory.quadBaseChange_isField_or_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:40:48.989978+00:00
-- url     : https://prove2.me/submissions/7942bade-68b0-4454-a50f-b4a0f61ccdbf

import Mathlib
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_16.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_IsHermHyperbolic
import Definitions.hex_7f.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadBaseChangeIsFieldOrSplit
import Theorems.hex_f5.hex_97.Thm_GlobalTheory_quadAlg_isField_or_split
import Theorems.hex_9b.hex_b1.Thm_GlobalTheory_quadExt_exists_skew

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
theorem _root_.solution :
    ∀ (F E K : Type) [Field F] [CharZero F] [Field E] [Algebra F E] [Field K] [Algebra F K] (σ : E →ₐ[F] E), Module.finrank F E = 2 → (∀ a, σ (σ a) = a) → (∃ a, σ a ≠ a) → (IsField (K ⊗[F] E) ∨ ∃ φ : K ⊗[F] E ≃+* K × K, ∀ x, φ (sigR K σ x) = (φ x).swap) ∧ ∃ (δ : K ⊗[F] E) (d : K), d ≠ 0 ∧ δ * δ = algebraMap K (K ⊗[F] E) d ∧ sigR K σ δ = -δ ∧ ∀ x : K ⊗[F] E, ∃ a b : K, x = algebraMap K (K ⊗[F] E) a + algebraMap K (K ⊗[F] E) b * δ := by
  intro F E K _ _ _ _ _ _ σ hr hσ hne
  obtain ⟨δ, d, hd, hδ, hs, hsp⟩ := quadExt_exists_skew σ hr hσ hne
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hd' : algebraMap F K d ≠ 0 := by simpa using hd
  have hδ' : ((1 : K) ⊗ₜ[F] δ) * ((1 : K) ⊗ₜ[F] δ) =
      algebraMap K (K ⊗[F] E) (algebraMap F K d) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hδ, one_mul, ← IsScalarTower.algebraMap_apply,
      Algebra.TensorProduct.algebraMap_apply']
  have hsig : ∀ (k : K) (x : E), sigR K σ (k ⊗ₜ[F] x) = k ⊗ₜ[F] σ x := fun k x => by
    simp [sigR]
  have hs' : sigR K σ ((1 : K) ⊗ₜ[F] δ) = -((1 : K) ⊗ₜ[F] δ) := by
    rw [hsig, hs, TensorProduct.tmul_neg]
  have hsp' : ∀ x : K ⊗[F] E, ∃ a b : K, x = algebraMap K (K ⊗[F] E) a +
      algebraMap K (K ⊗[F] E) b * ((1 : K) ⊗ₜ[F] δ) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul k x =>
      obtain ⟨a, b, rfl⟩ := hsp x
      refine ⟨a • k, b • k, ?_⟩
      rw [← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      simp [Algebra.TensorProduct.algebraMap_apply, TensorProduct.smul_tmul']
    | add x y hx hy =>
      obtain ⟨a, b, rfl⟩ := hx
      obtain ⟨c, e, rfl⟩ := hy
      exact ⟨a + c, b + e, by simp only [map_add]; ring⟩
  refine ⟨quadAlg_isField_or_split two_ne_zero (sigR K σ) (fun k => ?_) _ _ hd' hδ' hs' hsp',
    _, _, hd', hδ', hs', hsp'⟩
  rw [Algebra.TensorProduct.algebraMap_apply, hsig, map_one]
end GlobalTheory
