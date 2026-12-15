-- Prove2me | solution 1 for FermiTrotter.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:49:26.27098+00:00
-- url     : https://prove2.me/submissions/f83c80fc-1038-4f60-81be-38f99d8e166c

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace Kronecker

namespace FermiTrotter

lemma l2_quad_eq {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ (M *ᵥ x) =
      ⟪(WithLp.toLp 2 x : EuclideanSpace ℂ ι), Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 x)⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]

lemma l2_shift_psd {ι : Type} [Fintype ι] [DecidableEq ι] (mu : Matrix ι ι ℂ)
    (hmu : mu.IsHermitian) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ((opNorm mu : ℂ) • (1 : Matrix ι ι ℂ) + (σ : ℂ) • mu).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hmu.eq]
    simp
  set v : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) mu
  have hq : star x ⬝ᵥ (mu *ᵥ x) = ((⟪v, T v⟫_ℂ).re : ℂ) := by
    rw [l2_quad_eq]
    apply Complex.ext
    · rw [Complex.ofReal_re]
    · have := hmu.im_star_dotProduct_mulVec_self x
      rw [l2_quad_eq] at this
      simpa using this
  have hn : star x ⬝ᵥ x = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    have h1 := l2_quad_eq (1 : Matrix ι ι ℂ) x
    rw [Matrix.one_mulVec] at h1
    rw [h1, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hb : |(⟪v, T v⟫_ℂ).re| ≤ opNorm mu * ‖v‖ ^ 2 := by
    calc |(⟪v, T v⟫_ℂ).re| ≤ ‖⟪v, T v⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖v‖ * ‖T v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖T‖ * ‖v‖) := by gcongr; exact T.le_opNorm v
      _ = opNorm mu * ‖v‖ ^ 2 := by unfold opNorm; ring
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, hq, hn]
  have key : 0 ≤ opNorm mu * ‖v‖ ^ 2 + σ * (⟪v, T v⟫_ℂ).re := by
    rcases hσ with rfl | rfl
    · have := neg_abs_le (⟪v, T v⟫_ℂ).re; linarith
    · have := le_abs_self (⟪v, T v⟫_ℂ).re; linarith
  have : ((opNorm mu * ‖v‖ ^ 2 + σ * (⟪v, T v⟫_ℂ).re : ℝ) : ℂ) =
      (opNorm mu : ℂ) • ((‖v‖ ^ 2 : ℝ) : ℂ) + (σ : ℂ) • (((⟪v, T v⟫_ℂ).re : ℝ) : ℂ) := by
    simp
  rw [← this]
  exact Complex.zero_le_real.mpr key

lemma l2_block {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (P : Matrix ι ι ℂ) (B : ι → Matrix m m ℂ) :
    (Matrix.of fun (p : ι × m) (i : m) => B p.1 p.2 i)ᴴ * (P ⊗ₖ (1 : Matrix m m ℂ)) *
        (Matrix.of fun (p : ι × m) (i : m) => B p.1 p.2 i) =
      ∑ j, ∑ k, P j k • ((B j)ᴴ * B k) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  simp only [mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  conv_rhs => enter [2, c]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun c1 _ => ?_
  ring

end FermiTrotter

open FermiTrotter in
theorem solution {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (mu : Matrix ι ι ℂ) (hmu : mu.IsHermitian) (B : ι → Matrix m m ℂ) :
    ((∑ j, ∑ k, mu j k • ((B j)ᴴ * B k)) +
        (opNorm mu : ℂ) • ∑ j, (B j)ᴴ * B j).PosSemidef ∧
    ((opNorm mu : ℂ) • (∑ j, (B j)ᴴ * B j) -
        ∑ j, ∑ k, mu j k • ((B j)ᴴ * B k)).PosSemidef := by
  have hsum : ∀ σ : ℝ, ∑ j, ∑ k, ((opNorm mu : ℂ) • (1 : Matrix ι ι ℂ) + (σ : ℂ) • mu) j k •
      ((B j)ᴴ * B k) = (opNorm mu : ℂ) • (∑ j, (B j)ᴴ * B j) +
        (σ : ℂ) • ∑ j, ∑ k, mu j k • ((B j)ᴴ * B k) := by
    intro σ
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum, mul_smul]
  have h := fun σ hσ => ((l2_shift_psd mu hmu σ hσ).kronecker
      (Matrix.PosSemidef.one (n := m) (R := ℂ))).conjTranspose_mul_mul_same
      (Matrix.of fun (p : ι × m) (i : m) => B p.1 p.2 i)
  refine ⟨?_, ?_⟩
  · have h1 := h 1 (Or.inl rfl)
    rw [l2_block, hsum] at h1
    simpa [add_comm] using h1
  · have h2 := h (-1) (Or.inr rfl)
    rw [l2_block, hsum] at h2
    simpa [sub_eq_add_neg] using h2
