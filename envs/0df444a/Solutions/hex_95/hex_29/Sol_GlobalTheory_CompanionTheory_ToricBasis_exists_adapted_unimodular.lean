-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ToricBasis.exists_adapted_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:45.020935+00:00
-- url     : https://prove2.me/submissions/807f1eef-965f-4e45-b747-2780fdd206d6

import Mathlib
import Definitions.hex_45.hex_85.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsAdaptedUnimodular
import Theorems.hex_0b.hex_2f.Thm_GlobalTheory_CompanionTheory_ToricBasis_exists_adapted_basis
import Theorems.hex_71.hex_dc.Thm_GlobalTheory_CompanionTheory_ToricBasis_quad_nonneg
import Theorems.hex_96.hex_3e.Thm_GlobalTheory_CompanionTheory_ToricBasis_mulVec_eq_zero_of_quad
import Theorems.hex_1d.hex_87.Thm_GlobalTheory_CompanionTheory_ToricBasis_symm_of_posSemidef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
namespace GlobalTheory.CompanionTheory.ToricBasis
private theorem transpose_mul_mul_apply_eq_dot_product_mul_vec {m n R : Type*} [Fintype m]
    [CommSemiring R] (P : Matrix m n R) (A : Matrix m m R) (x y : n) :
    (Pᵀ * A * P) x y = Pᵀ x ⬝ᵥ A *ᵥ Pᵀ y := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring
end GlobalTheory.CompanionTheory.ToricBasis
end

set_option autoImplicit false
open Matrix Filter Topology
open scoped BigOperators ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ToricBasis
namespace GlobalTheory.CompanionTheory.ToricBasis
theorem _root_.solution :
    ∀ (g : ℕ) (J : Type) [Fintype J] (B : J → Matrix (Fin g) (Fin g) ℤ), (∀ j, ((B j).map (fun x : ℤ => (x : ℝ))).PosSemidef) → ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ Fin g) (Q : Matrix (Fin g) (Fin g) ℤ), IsUnit Q.det ∧ (∀ j k l, ((Qᵀ * B j * Q).submatrix e e) (Sum.inr k) l = 0 ∧ ((Qᵀ * B j * Q).submatrix e e) l (Sum.inr k) = 0) ∧ ((((Qᵀ * (∑ j, B j) * Q).submatrix e e).toBlocks₁₁).map (fun x : ℤ => (x : ℝ))).PosDef := by
  intro g J _ B hB
  obtain ⟨S, hSdef⟩ : ∃ S : Matrix (Fin g) (Fin g) ℤ, S = ∑ j, B j := ⟨_, rfl⟩
  rw [← hSdef]
  have hSpsd : (S.map (fun x : ℤ => (x : ℝ))).PosSemidef := by
    have hmap : S.map (fun x : ℤ => (x : ℝ)) = ∑ j, (B j).map (fun x : ℤ => (x : ℝ)) := by
      ext i i'
      simp only [hSdef, Matrix.map_apply, Matrix.sum_apply, Int.cast_sum]
    rw [hmap]
    exact Matrix.posSemidef_sum Finset.univ fun j _ => hB j
  obtain ⟨r, s, b, hker, hinj⟩ := GlobalTheory.CompanionTheory.ToricBasis.exists_adapted_basis (Matrix.mulVecLin S)
  have hcard : g = r + s := by
    have h := Module.finrank_eq_card_basis b
    rwa [Module.finrank_fin_fun ℤ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  obtain ⟨e⟩ : Nonempty (Fin r ⊕ Fin s ≃ Fin g) := ⟨finSumFinEquiv.trans (finCongr hcard.symm)⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix (Fin g) (Fin g) ℤ,
      Q = (Pi.basisFun ℤ (Fin g)).toMatrix (b.reindex e) := ⟨_, rfl⟩
  have hQ : ∀ i m, Q i m = b (e.symm m) i := by
    intro i m
    rw [hQdef, Module.Basis.toMatrix_apply, Pi.basisFun_repr, Module.Basis.reindex_apply]
  have hunit : IsUnit Q.det := by
    rw [hQdef]
    letI := Module.Basis.invertibleToMatrix (Pi.basisFun ℤ (Fin g)) (b.reindex e)
    exact Matrix.isUnit_det_of_invertible _
  have hcol : ∀ α, Qᵀ (e α) = b α := fun α => funext fun i => by
    rw [Matrix.transpose_apply, hQ, e.symm_apply_apply]
  have hentry : ∀ (X : Matrix (Fin g) (Fin g) ℤ) (α β : Fin r ⊕ Fin s),
      ((Qᵀ * X * Q).submatrix e e) α β = b α ⬝ᵥ X *ᵥ b β := by
    intro X α β
    rw [Matrix.submatrix_apply, transpose_mul_mul_apply_eq_dot_product_mul_vec, hcol, hcol]
  have hBk : ∀ j k, B j *ᵥ b (Sum.inr k) = 0 := by
    intro j k
    have hSk : S *ᵥ b (Sum.inr k) = 0 := by
      have h := hker k
      rwa [Matrix.mulVecLin_apply] at h
    have hsum : ∑ i, b (Sum.inr k) ⬝ᵥ B i *ᵥ b (Sum.inr k) = 0 := by
      rw [← dotProduct_sum, ← Matrix.sum_mulVec, ← hSdef, hSk, dotProduct_zero]
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      GlobalTheory.CompanionTheory.ToricBasis.quad_nonneg (hB i) _)).mp hsum j
        (Finset.mem_univ _)
    exact GlobalTheory.CompanionTheory.ToricBasis.mulVec_eq_zero_of_quad (hB j) _ hj
  refine ⟨r, s, e, Q, hunit, ?_, ?_⟩
  · intro j k l
    refine ⟨?_, ?_⟩
    · rw [hentry, Matrix.dotProduct_mulVec,
        ← GlobalTheory.CompanionTheory.ToricBasis.symm_of_posSemidef (hB j), Matrix.vecMul_transpose, hBk,
        zero_dotProduct]
    · rw [hentry, hBk, dotProduct_zero]
  · obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin g) (Fin r) ℤ, ∀ i a, C i a = b (Sum.inl a) i :=
      ⟨Matrix.of fun i a => b (Sum.inl a) i, fun _ _ => rfl⟩
    have hCt : ∀ a, Cᵀ a = b (Sum.inl a) := fun a => funext fun i => by
      rw [Matrix.transpose_apply, hC]
    have hMC : ((Qᵀ * S * Q).submatrix e e).toBlocks₁₁ = Cᵀ * S * C := by
      ext a a'
      rw [transpose_mul_mul_apply_eq_dot_product_mul_vec, hCt, hCt, ← hentry]
      rfl
    rw [hMC]
    have hN : (Cᵀ * S * C).map (fun x : ℤ => (x : ℝ)) =
        (C.map (fun x : ℤ => (x : ℝ)))ᴴ * S.map (fun x : ℤ => (x : ℝ)) *
          C.map (fun x : ℤ => (x : ℝ)) := by
      ext a a'
      simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.transpose_apply, star_trivial, Int.cast_sum, Int.cast_mul]
    have hNpsd : ((Cᵀ * S * C).map (fun x : ℤ => (x : ℝ))).PosSemidef := by
      rw [hN]
      exact hSpsd.conjTranspose_mul_mul_same _
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hNpsd.isHermitian ?_
    intro x hx
    refine lt_of_le_of_ne (hNpsd.dotProduct_mulVec_nonneg x) fun h0 => ?_
    have hNx := (hNpsd.dotProduct_mulVec_zero_iff x).mp h0.symm
    have hdetN : ((Cᵀ * S * C).map (fun x : ℤ => (x : ℝ))).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, hNx⟩
    have hdetZ : (Cᵀ * S * C).det = 0 := by
      have h1 : (((Cᵀ * S * C).det : ℤ) : ℝ) = 0 := by
        rw [← hdetN]
        have h2 := RingHom.map_det (Int.castRingHom ℝ) (Cᵀ * S * C)
        rw [RingHom.mapMatrix_apply] at h2
        exact h2
      exact_mod_cast h1
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetZ
    have hquad : (C *ᵥ v) ⬝ᵥ S *ᵥ (C *ᵥ v) = 0 := by
      have h3 : v ⬝ᵥ (Cᵀ * S * C) *ᵥ v = (C *ᵥ v) ⬝ᵥ S *ᵥ (C *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec v (Cᵀ * S) C, ← Matrix.mulVec_mulVec (C *ᵥ v) Cᵀ S,
          Matrix.dotProduct_mulVec v Cᵀ, Matrix.vecMul_transpose C v]
      rw [← h3, hv0, dotProduct_zero]
    have hSw := GlobalTheory.CompanionTheory.ToricBasis.mulVec_eq_zero_of_quad hSpsd
      (C *ᵥ v) hquad
    have hCv : C *ᵥ v = ∑ a, v a • b (Sum.inl a) := by
      ext i
      rw [Finset.sum_apply]
      simp only [Matrix.mulVec, dotProduct, hC, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    exact hv (hinj v (by rw [Matrix.mulVecLin_apply, ← hCv]; exact hSw))
end GlobalTheory.CompanionTheory.ToricBasis
