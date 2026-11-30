-- Prove2me | solution 1 for GlobalTheory.CMNorm.associated_det_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:33:45.900987+00:00
-- url     : https://prove2.me/submissions/8c055bea-65e1-4765-9e34-7322026b664e

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition
import Theorems.hex_c5.hex_0f.Thm_GlobalTheory_CMNorm_invol
import Theorems.hex_a9.hex_43.Thm_GlobalTheory_CMNorm_adj
import Theorems.hex_88.hex_29.Thm_GlobalTheory_CMNorm_lam_apply
import Theorems.hex_9b.hex_99.Thm_GlobalTheory_CMNorm_lam_inj
import Theorems.hex_be.hex_7d.Thm_GlobalTheory_CMNorm_lam_onto
import Theorems.hex_6b.hex_3d.Thm_GlobalTheory_CMNorm_exists_gram
import Theorems.hex_8a.hex_2c.Thm_GlobalTheory_CMNorm_frame_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
namespace GlobalTheory.CMNorm
theorem _root_.solution : ∀ (A R Λ : Type) [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R] (ι : Λ →+* R),
    Submodule.span A (Set.range ι) = ⊤ → ∀ (c : Λ →+* Λ) (cR : R →ₐ[A] R), (∀ a, cR (ι a) = ι (c a)) →
    (∀ a, c (c a) = a) →
    ∀ (T₁ T₂ T : Type) [AddCommGroup T₁] [Module A T₁] [AddCommGroup T₂] [Module A T₂] [AddCommGroup T] [Module A T]
      (ρ₁ : Λ →+* Module.End A T₁) (ρ₂ : Λ →+* Module.End A T₂) (ρ : Λ →+* Module.End A T)
      (e₁ : LinearMap.BilinForm A T₁) (e₂ : LinearMap.BilinForm A T₂) (e : LinearMap.BilinForm A T),
      Function.Bijective e₁ → Function.Bijective e₂ → Function.Bijective e →
      (∀ a x y, e₁ (ρ₁ a x) y = e₁ x (ρ₁ (c a) y)) → (∀ a x y, e₂ (ρ₂ a x) y = e₂ x (ρ₂ (c a) y)) →
      (∀ a x y, e (ρ a x) y = e x (ρ (c a) y)) →
    ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (φ₁ : m → (T₁ →ₗ[A] T)) (φ₂ : n → (T₂ →ₗ[A] T)) (g₁ : Matrix m m Λ) (g₂ : Matrix n n Λ),
      (∀ k a x, φ₁ k (ρ₁ a x) = ρ a (φ₁ k x)) → (∀ k a x, φ₂ k (ρ₂ a x) = ρ a (φ₂ k x)) →
      (∀ k l x y, e (φ₁ k x) (φ₁ l y) = e₁ (ρ₁ (g₁ k l) x) y) →
      (∀ k l x y, e (φ₂ k x) (φ₂ l y) = e₂ (ρ₂ (g₂ k l) x) y) →
      (∀ k l x y, e (φ₁ k x) (φ₂ l y) = 0) → (∀ k l x y, e (φ₂ k x) (φ₁ l y) = 0) →
    ∀ (f₁ : (Unit → R) ≃ₗ[A] T₁) (f₂ : (Unit → R) ≃ₗ[A] T₂) (f : (m ⊕ n → R) ≃ₗ[A] T),
      (∀ a r, f₁ (ι a • r) = ρ₁ a (f₁ r)) → (∀ a r, f₂ (ι a • r) = ρ₂ a (f₂ r)) →
      (∀ a r, f (ι a • r) = ρ a (f r)) →
    ∀ M : Matrix (m ⊕ n) (m ⊕ n) R, (∀ k, f (M (Sum.inl k)) = φ₁ k (f₁ 1)) →
      (∀ k, f (M (Sum.inr k)) = φ₂ k (f₂ 1)) →
      Associated (M.det * cR M.det) (ι (g₁.det * g₂.det)) := by
  intro A R Λ _ _ _ _ ι hspan c cR hc hcc T₁ T₂ T _ _ _ _ _ _ ρ₁ ρ₂ ρ e₁ e₂ e he₁ he₂ he
    ha₁ ha₂ ha m n _ _ _ _ φ₁ φ₂ g₁ g₂ hφ₁ hφ₂ hg₁ hg₂ h12 h21 f₁ f₂ f hf₁ hf₂ hf M hM₁ hM₂
  have hinv := invol ι hspan c cR hc hcc
  have hinj := lam_inj ι hspan c cR hc hcc ρ₁ e₁ he₁ ha₁ f₁ hf₁
  have honto := lam_onto ι hspan c cR hc hcc ρ₁ e₁ he₁ ha₁ f₁ hf₁
  obtain ⟨H, hH, hHf⟩ := exists_gram cR hinv _ hinj honto e he.2 f (adj ι hspan c cR hc ρ e ha f hf)
  obtain ⟨W, hW, hWf⟩ := exists_gram cR hinv _ hinj honto e₂ he₂.2 f₂
    (adj ι hspan c cR hc ρ₂ e₂ ha₂ f₂ hf₂)
  rw [Matrix.det_unique] at hW
  have hr₁ := fun k => frame_row ι hspan ρ₁ ρ (φ₁ k) (hφ₁ k) f₁ f hf₁ hf _ (hM₁ k)
  have hr₂ := fun k => frame_row ι hspan ρ₂ ρ (φ₂ k) (hφ₂ k) f₂ f hf₂ hf _ (hM₂ k)
  have hent : ∀ i j (b : R), (∀ r : R, e (f (r • M i)) (f (M j)) = lam e₁ f₁ (r * b)) →
      (M * H * (M.map cR)ᵀ) i j = b := by
    intro i j b hb
    rw [← sub_eq_zero]
    refine hinj _ fun r => ?_
    rw [mul_sub, map_sub, sub_eq_zero, ← hb, hHf]
    congr 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hmat : M * H * (M.map cR)ᵀ =
      Matrix.fromBlocks (g₁.map ι) 0 0 (W default default • g₂.map ι) := by
    ext i j
    refine hent i j _ fun r => ?_
    rcases i with i | i <;> rcases j with j | j
    · rw [hr₁, hM₁, hg₁, ← hf₁, smul_smul, lam_apply]
      simp [mul_comm]
    · rw [hr₁, hM₂, h12]; simp
    · rw [hr₂, hM₁, h21]; simp
    · rw [hr₂, hM₂, hg₂, ← hf₂, smul_smul, hWf]
      congr 1
      simp only [Finset.univ_unique, Finset.sum_singleton, Pi.one_apply, map_one,
        Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      ring
  have hdet := congrArg Matrix.det hmat
  have hc' : (M.map cR).det = cR M.det := (AlgHom.map_det cR M).symm
  have hi₁ : (g₁.map ι).det = ι g₁.det := (RingHom.map_det ι g₁).symm
  have hi₂ : (g₂.map ι).det = ι g₂.det := (RingHom.map_det ι g₂).symm
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_smul, hc', hi₁, hi₂] at hdet
  have hfin : M.det * cR M.det * H.det =
      ι (g₁.det * g₂.det) * W default default ^ Fintype.card n := by
    rw [map_mul]; linear_combination hdet
  refine (associated_mul_unit_right _ _ hH).trans ?_
  rw [hfin]
  exact associated_mul_unit_left _ _ (hW.pow _)
end GlobalTheory.CMNorm
