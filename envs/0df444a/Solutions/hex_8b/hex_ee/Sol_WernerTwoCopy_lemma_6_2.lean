-- Prove2me | solution 1 for WernerTwoCopy.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T14:28:11.15192+00:00
-- url     : https://prove2.me/submissions/67de629b-813f-4de7-b76b-933e6841a21a

import Mathlib
import Definitions.hex_d3.hex_40.Def_WernerTwoCopy_Inner

namespace WernerTwoCopy

open Matrix
open scoped ComplexConjugate ComplexOrder

lemma w62_dot_C {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N → ℂ) :
    star (C *ᵥ a) ⬝ᵥ (C *ᵥ b) = star a ⬝ᵥ ((Cᴴ * C) *ᵥ b) := by
  rw [star_mulVec, ← mulVec_mulVec]; simp only [dotProduct_mulVec]

theorem w62_main (N : ℕ) (C : Matrix (Fin N) (Fin N) ℂ) :
    ∃ (μ : Fin C.rank → ℝ) (u v : Fin C.rank → Fin N → ℂ), (∀ i, 0 < μ i) ∧
      (∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) ∧
      C = ∑ i, ((μ i : ℂ)) • outer (u i) (v i) := by
  classical
  set hH := isHermitian_conjTranspose_mul_self C with hHdef
  set lam := hH.eigenvalues with hlam
  set w : Fin N → Fin N → ℂ := fun j => (hH.eigenvectorBasis j).ofLp with hwdef
  have hlam0 : ∀ j, 0 ≤ lam j := fun j => (posSemidef_conjTranspose_mul_self C).eigenvalues_nonneg j
  have hw : ∀ j, (Cᴴ * C) *ᵥ w j = (lam j : ℂ) • w j := by
    intro j
    have := hH.mulVec_eigenvectorBasis j
    rw [hwdef]; simp only
    rw [this]; ext k; simp [Complex.real_smul, hlam]
  have hon : ∀ i j, star (w i) ⬝ᵥ w j = if i = j then 1 else 0 := by
    intro i j
    have := orthonormal_iff_ite.mp (hH.eigenvectorBasis.orthonormal) i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    exact this
  have hnorm : ∀ j, star (C *ᵥ w j) ⬝ᵥ (C *ᵥ w j) = (lam j : ℂ) := by
    intro j; rw [w62_dot_C, hw, dotProduct_smul, hon, if_pos rfl, smul_eq_mul, mul_one]
  have hzero : ∀ j, lam j = 0 → C *ᵥ w j = 0 := by
    intro j hj; rw [← dotProduct_star_self_eq_zero, hnorm, hj, Complex.ofReal_zero]
  have hcard : Fintype.card {j // lam j ≠ 0} = C.rank := by
    rw [← hH.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self]
  set e : Fin C.rank ≃ {j // lam j ≠ 0} := (Fintype.equivFinOfCardEq hcard).symm
  have hpos : ∀ i, 0 < lam (e i) := fun i => lt_of_le_of_ne (hlam0 _) (Ne.symm (e i).2)
  refine ⟨fun i => Real.sqrt (lam (e i)), fun i => ((Real.sqrt (lam (e i)) : ℂ))⁻¹ • (C *ᵥ w (e i)),
    fun i => w (e i), fun i => Real.sqrt_pos.mpr (hpos i), ?_, ?_, ?_⟩
  · intro i j
    have hsi : (Real.sqrt (lam (e i)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hpos i)).ne'
    have hsj : (Real.sqrt (lam (e j)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hpos j)).ne'
    rw [star_smul, smul_dotProduct, dotProduct_smul, w62_dot_C, hw, dotProduct_smul, hon]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      have hsq : (Real.sqrt (lam (e i)) : ℂ) * (Real.sqrt (lam (e i)) : ℂ) = (lam (e i) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam0 _)]
      simp only [smul_eq_mul, mul_one, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← hsq]; field_simp
    · have hne : (e i : Fin N) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
      rw [if_neg hne, if_neg hij]; simp
  · intro i j
    rw [hon]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (e i : Fin N) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
      rw [if_neg hne, if_neg hij]
  · -- reconstruct C
    have hterm : ∀ i, ((Real.sqrt (lam (e i)) : ℝ) : ℂ) •
        outer (((Real.sqrt (lam (e i)) : ℂ))⁻¹ • (C *ᵥ w (e i))) (w (e i)) =
        outer (C *ᵥ w (e i)) (w (e i)) := by
      intro i
      have hs : (Real.sqrt (lam (e i)) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (hpos i)).ne'
      ext a b
      simp only [outer, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
    simp only [hterm]
    have hsum1 : ∑ i, outer (C *ᵥ w (e i)) (w (e i)) =
        ∑ s : {j // lam j ≠ 0}, outer (C *ᵥ w s) (w s) :=
      Equiv.sum_comp e (fun s => outer (C *ᵥ w s) (w s))
    have hsum2 : ∑ s : {j // lam j ≠ 0}, outer (C *ᵥ w s) (w s) =
        ∑ j, outer (C *ᵥ w j) (w j) := by
      rw [← Finset.sum_subtype (Finset.univ.filter (fun j => lam j ≠ 0)) (by simp)
        (fun j => outer (C *ᵥ w j) (w j))]
      apply Finset.sum_filter_of_ne
      intro j _ hj h0
      apply hj; rw [hzero j h0]; ext a b; simp [outer]
    rw [hsum1, hsum2]
    have hU := (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2)
    ext a b
    rw [Matrix.sum_apply]
    simp only [outer, vecMulVec_apply, mulVec, dotProduct, Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ c, ∑ j, C a c * w j c * star (w j b) = C a c * (if c = b then 1 else 0) := by
      intro c
      have h1 := congrFun (congrFun hU c) b
      simp only [Matrix.mul_apply, star_apply, Matrix.one_apply,
        hH.eigenvectorUnitary_apply] at h1
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hwdef]; ring
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

end WernerTwoCopy

theorem solution (N : ℕ) (C : Matrix (Fin N) (Fin N) ℂ) :
    ∃ (μ : Fin C.rank → ℝ) (u v : Fin C.rank → Fin N → ℂ), (∀ i, 0 < μ i) ∧
      (∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) ∧
      (∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) ∧
      C = ∑ i, ((μ i : ℂ)) • WernerTwoCopy.outer (u i) (v i) :=
  WernerTwoCopy.w62_main N C
