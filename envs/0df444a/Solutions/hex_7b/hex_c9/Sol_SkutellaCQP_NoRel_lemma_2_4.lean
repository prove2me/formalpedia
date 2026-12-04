-- Prove2me | solution 1 for SkutellaCQP.NoRel.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T20:11:06.267883+00:00
-- url     : https://prove2.me/submissions/f102a05d-7f03-4d32-bb70-4fbace7eb6c8

import Mathlib
import Definitions.hex_de.hex_ce.Def_SkutellaCQP_NoRel_Setting
import Theorems.hex_45.hex_74.Thm_SkutellaCQP_NoRel_cqp_psd

open Matrix SkutellaCQP.NoRel

theorem quad_convex {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (hM : M.PosSemidef)
    (c : ι → ℝ) (α : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ι → ℝ => α * (c ⬝ᵥ x) + (1 / 2) * (x ⬝ᵥ (M *ᵥ x))) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    have := hM.isHermitian
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    rw [this]
  have hq := hM.dotProduct_mulVec_nonneg (x - y)
  simp only [star_trivial] at hq
  have hb' : b = 1 - a := by linarith
  subst hb'
  simp only [smul_eq_mul, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, mulVec_sub, dotProduct_sub, sub_dotProduct] at hq ⊢
  rw [hsym y x] at hq ⊢
  nlinarith [mul_nonneg ha hb]

theorem solution (γ : ℝ) :
    (∀ (m n : ℕ) (p : Fin m → Fin n → ℝ) (w : Fin n → ℝ), (∀ i j, 0 < p i j) → (∀ j, 0 ≤ w j) →
      ConvexOn ℝ Set.univ (fun x : Fin m × Fin n → ℝ =>
        (1 - γ) * (cvec p w ⬝ᵥ x) +
          (1 / 2) * (x ⬝ᵥ ((Dmat p w + (2 * γ) • Matrix.diagonal (cvec p w)) *ᵥ x)))) ↔
    1 / 2 ≤ γ := by
  constructor
  · intro h
    by_contra hγ
    push Not at hγ
    have hc := (h 1 2 (fun _ _ => 1) (fun _ => 1) (fun _ _ => one_pos) (fun _ => zero_le_one)).2
      (Set.mem_univ (fun x : Fin 1 × Fin 2 => if x.2 = 0 then (1 : ℝ) else -1))
      (Set.mem_univ (fun x : Fin 1 × Fin 2 => if x.2 = 0 then (-1 : ℝ) else 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have d00 : Dmat (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1) (0, 0) (0, 0) = 0 := by
      simp [Dmat]
    have d11 : Dmat (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1) (0, 1) (0, 1) = 0 := by
      simp [Dmat]
    have d01 : Dmat (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1) (0, 0) (0, 1) = 1 := by
      simp [Dmat, prec]
    have d10 : Dmat (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1) (0, 1) (0, 0) = 1 := by
      simp [Dmat, prec]
    have c0 : ∀ x, cvec (fun (_ : Fin 1) (_ : Fin 2) => (1 : ℝ)) (fun _ => 1) x = 1 := by
      intro x; simp [cvec]
    simp only [smul_eq_mul, dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Pi.add_apply, Pi.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply] at hc
    norm_num [d00, d11, d01, d10, c0] at hc
    linarith
  · intro hγ m n p w hp hw
    have hc : ∀ x, 0 ≤ cvec p w x := fun x => mul_nonneg (hw _) (hp _ _).le
    have hM : (Dmat p w + (2 * γ) • Matrix.diagonal (cvec p w)).PosSemidef := by
      have : Dmat p w + (2 * γ) • Matrix.diagonal (cvec p w) =
          (Dmat p w + Matrix.diagonal (cvec p w)) + (2 * γ - 1) • Matrix.diagonal (cvec p w) := by
        rw [sub_smul, one_smul]; abel
      rw [this]
      exact (cqp_psd p w hp hw).add ((PosSemidef.diagonal hc).smul (by linarith))
    exact quad_convex _ hM _ _
