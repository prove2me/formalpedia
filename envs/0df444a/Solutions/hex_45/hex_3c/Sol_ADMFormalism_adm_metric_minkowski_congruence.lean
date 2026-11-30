-- Prove2me | solution 1 for ADMFormalism.adm_metric_minkowski_congruence
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T13:44:37.500268+00:00
-- url     : https://prove2.me/submissions/267e50c7-357d-402a-87d4-ecf0341bf05f

import Mathlib
import Definitions.hex_7a.hex_57.Def_ADMFormalism
open ADMFormalism Matrix

lemma exists_normalizer (γ : Matrix (Fin 3) (Fin 3) ℝ) (hγ : γ.PosDef) :
    ∃ M M' : Matrix (Fin 3) (Fin 3) ℝ, M * M' = 1 ∧ M' * M = 1 ∧ Mᵀ * γ * M = 1 := by
  set hH := hγ.1
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : γ = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star U := hH.spectral_theorem
  have hstar : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  set lam := hH.eigenvalues
  have hlam : ∀ i, 0 < lam i := hγ.eigenvalues_pos
  set d : Fin 3 → ℝ := fun i => 1 / Real.sqrt (lam i)
  set d' : Fin 3 → ℝ := fun i => Real.sqrt (lam i)
  have hdd : ∀ i, d i * d' i = 1 := fun i => by
    simp only [d, d']; field_simp [(Real.sqrt_pos.mpr (hlam i)).ne']
  refine ⟨U * diagonal d, diagonal d' * Uᵀ, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal d), diagonal_mul_diagonal]
    rw [show (fun i => d i * d' i) = fun _ => (1 : ℝ) from funext hdd, diagonal_one, Matrix.one_mul,
      ← hstar, hU1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, ← hstar, hU2, Matrix.one_mul, diagonal_mul_diagonal]
    rw [show (fun i => d' i * d i) = fun _ => (1 : ℝ) from funext fun i => by rw [mul_comm]; exact hdd i,
      diagonal_one]
  · rw [Matrix.transpose_mul, diagonal_transpose, hspec, ← hstar]
    have : diagonal d * star U * (U * diagonal (RCLike.ofReal ∘ lam) * star U) * (U * diagonal d)
        = diagonal d * (star U * U) * diagonal (RCLike.ofReal ∘ lam) * (star U * U) * diagonal d := by
      simp only [Matrix.mul_assoc]
    rw [this, hU2, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1; funext i
    simp only [Function.comp, RCLike.ofReal_real_eq_id, id, d]
    have hs := Real.sq_sqrt (hlam i).le
    have hs0 := (Real.sqrt_pos.mpr (hlam i)).ne'
    field_simp
    linarith

lemma quad_dot (γ : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3 → ℝ) :
    ∑ i, ∑ j, γ i j * a i * a j = a ⬝ᵥ (γ *ᵥ a) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma gamma_quad (γ M : Matrix (Fin 3) (Fin 3) ℝ) (h : Mᵀ * γ * M = 1) (y : Fin 3 → ℝ) :
    ∑ i, ∑ j, γ i j * (M *ᵥ y) i * (M *ᵥ y) j = ∑ i, (y i) ^ 2 := by
  rw [quad_dot]
  have e := dotProduct_mulVec y Mᵀ (γ *ᵥ (M *ᵥ y))
  rw [vecMul_transpose] at e
  rw [← e, mulVec_mulVec, mulVec_mulVec, h, one_mulVec]
  simp [dotProduct, sq]

theorem solution (D : ADMFormalism.ADMData) (t : ℝ) (x : ADMFormalism.Spc3) :
    ∃ L : ADMFormalism.Spc4 ≃ₗ[ℝ] ADMFormalism.Spc4, ∀ u : ADMFormalism.Spc4,
      ADMFormalism.admForm D t x (L u) (L u) = -(u.1) ^ 2 + ∑ i, (u.2 i) ^ 2 := by
  obtain ⟨M, M', h1, h2, h3⟩ := exists_normalizer (D.γ t x) (D.hγpd t x)
  set N := D.N t x
  have hN : N ≠ 0 := (D.hN t x).ne'
  set s := D.ns t x
  let L : Spc4 ≃ₗ[ℝ] Spc4 :=
    { toFun := fun u => (u.1 / N, M *ᵥ u.2 - (u.1 / N) • s)
      invFun := fun w => (N * w.1, M' *ᵥ (w.2 + w.1 • s))
      map_add' := fun u v => by
        ext <;> simp [add_div, mulVec_add, add_smul] <;> ring
      map_smul' := fun a u => by
        ext <;> simp [mulVec_smul, smul_sub, mul_div_assoc, smul_smul] <;> ring
      left_inv := fun u => by
        ext
        · simp; field_simp
        · simp [mulVec_mulVec, h2]
      right_inv := fun w => by
        ext
        · simp; field_simp
        · simp [mulVec_mulVec, h1, hN] }
  refine ⟨L, fun u => ?_⟩
  have hL : ∀ i, (L u).2 i + s i * (L u).1 = (M *ᵥ u.2) i := fun i => by
    simp [L]; ring
  simp only [admForm]
  rw [show (∑ i, ∑ j, D.γ t x i j * ((L u).2 i + D.ns t x i * (L u).1) * ((L u).2 j + D.ns t x j * (L u).1))
      = ∑ i, ∑ j, D.γ t x i j * (M *ᵥ u.2) i * (M *ᵥ u.2) j by simp only [← hL]; rfl]
  rw [gamma_quad _ _ h3]
  simp only [L, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, N]
  have hN' : D.N t x ≠ 0 := hN
  field_simp
