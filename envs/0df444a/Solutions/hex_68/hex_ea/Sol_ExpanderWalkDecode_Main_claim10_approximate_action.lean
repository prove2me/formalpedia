-- Prove2me | solution 1 for ExpanderWalkDecode.Main.claim10_approximate_action
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:06:26.164095+00:00
-- url     : https://prove2.me/submissions/ca7aa3ab-98fb-4e86-bdaf-f2833233ed69

import Mathlib
import Definitions.hex_01.hex_58.Def_ExpanderWalkDecode_Main_Decoder

open ExpanderWalkDecode.Main
open scoped Matrix

namespace P2M_68ea8ee8

open Matrix

variable {d : ℕ}

theorem unitary_mul_transpose {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ = 1 := by
  have := Matrix.mem_unitaryGroup_iff.mp hM.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem transpose_mul_unitary {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *
      (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  have := Matrix.mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.2
  rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this

theorem coef_eq {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (v : Fin d → ℝ) (k : Fin d) :
    (hM.eigenvectorBasis k).ofLp ⬝ᵥ v =
      ((hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ v) k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply]

theorem parseval {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (w w' : Fin d → ℝ) :
    w ⬝ᵥ w' = ∑ k, ((hM.eigenvectorBasis k).ofLp ⬝ᵥ w) * ((hM.eigenvectorBasis k).ofLp ⬝ᵥ w') := by
  simp_rw [coef_eq hM]
  set U : Matrix (Fin d) (Fin d) ℝ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  change w ⬝ᵥ w' = (Uᵀ *ᵥ w) ⬝ᵥ (Uᵀ *ᵥ w')
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
    unitary_mul_transpose hM, Matrix.one_mulVec]

theorem orth {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (k l : Fin d) :
    (hM.eigenvectorBasis k).ofLp ⬝ᵥ (hM.eigenvectorBasis l).ofLp = if k = l then 1 else 0 := by
  have h := congrFun (congrFun (transpose_mul_unitary hM) k) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← h]
  simp only [dotProduct, Matrix.transpose_apply, Matrix.IsHermitian.eigenvectorUnitary_apply]


theorem vecMulVec_mulVec' (u v w : Fin d → ℝ) : Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext j
  simp [Matrix.vecMulVec, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm]

theorem key {ι : Type*} (s : Finset ι) (c : ι → Fin d → ℝ) (i0 : ι) (hi0 : i0 ∈ s)
    (θ : ℝ) (hθ : 0 < θ) (y z : Fin d → ℝ) (hc : c i0 = z + y) :
    (((2:ℝ) • specProj (∑ i ∈ s, Matrix.vecMulVec (c i) (c i)) θ - 1) *ᵥ y - z) ⬝ᵥ
      (((2:ℝ) • specProj (∑ i ∈ s, Matrix.vecMulVec (c i) (c i)) θ - 1) *ᵥ y - z)
      ≤ θ + θ⁻¹ * ∑ i ∈ s, ((z - y) ⬝ᵥ c i) ^ 2 := by
  set M := ∑ i ∈ s, Matrix.vecMulVec (c i) (c i) with hMdef
  have hM : M.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp [M, Matrix.sum_apply, Matrix.vecMulVec_apply, mul_comm]
  have hMt : Mᵀ = M := by
    have := hM.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  -- quadratic form
  have hquad : ∀ w : Fin d → ℝ, w ⬝ᵥ (M *ᵥ w) = ∑ i ∈ s, (c i ⬝ᵥ w) ^ 2 := by
    intro w
    rw [Matrix.sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vecMulVec_mulVec', dotProduct_smul, smul_eq_mul, dotProduct_comm, sq]
  have hsymm : ∀ v w : Fin d → ℝ, v ⬝ᵥ (M *ᵥ w) = (M *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [Matrix.dotProduct_mulVec]
    congr 1
    conv_lhs => rw [← hMt]
    exact Matrix.vecMul_transpose M v
  set e : Fin d → Fin d → ℝ := fun k => (hM.eigenvectorBasis k).ofLp with he
  set lam : Fin d → ℝ := hM.eigenvalues with hlam
  have hpars : ∀ w w' : Fin d → ℝ, w ⬝ᵥ w' = ∑ k, (e k ⬝ᵥ w) * (e k ⬝ᵥ w') := parseval hM
  have horth : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0 := orth hM
  have heig : ∀ k, M *ᵥ e k = lam k • e k := hM.mulVec_eigenvectorBasis
  have hcoefM : ∀ k w, e k ⬝ᵥ (M *ᵥ w) = lam k * (e k ⬝ᵥ w) := by
    intro k w
    rw [hsymm, heig, smul_dotProduct, smul_eq_mul]
  have hquad2 : ∀ w : Fin d → ℝ, w ⬝ᵥ (M *ᵥ w) = ∑ k, lam k * (e k ⬝ᵥ w) ^ 2 := by
    intro w
    rw [hpars]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcoefM]; ring
  have hlam_nn : ∀ k, 0 ≤ lam k := by
    intro k
    have h1 : e k ⬝ᵥ (M *ᵥ e k) = lam k := by
      rw [hcoefM, horth, if_pos rfl, mul_one]
    rw [← h1, hquad]
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  -- the projection
  have hspec : specProj M θ = ∑ k, if θ ≤ lam k then Matrix.vecMulVec (e k) (e k) else 0 := by
    unfold specProj
    rw [dif_pos hM]
  have hPi : ∀ l w, e l ⬝ᵥ (specProj M θ *ᵥ w) = if θ ≤ lam l then e l ⬝ᵥ w else 0 := by
    intro l w
    rw [hspec, Matrix.sum_mulVec, dotProduct_sum]
    have : ∀ k, e l ⬝ᵥ ((if θ ≤ lam k then Matrix.vecMulVec (e k) (e k) else 0) *ᵥ w) =
        if k = l then (if θ ≤ lam l then e l ⬝ᵥ w else 0) else 0 := by
      intro k
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos rfl]
        by_cases h1 : θ ≤ lam k
        · rw [if_pos h1, if_pos h1, vecMulVec_mulVec', dotProduct_smul, smul_eq_mul, horth,
            if_pos rfl, mul_one]
        · rw [if_neg h1, if_neg h1, Matrix.zero_mulVec, dotProduct_zero]
      · rw [if_neg hkl]
        by_cases h1 : θ ≤ lam k
        · rw [if_pos h1, vecMulVec_mulVec', dotProduct_smul, smul_eq_mul, horth,
            if_neg (Ne.symm hkl), mul_zero]
        · rw [if_neg h1, Matrix.zero_mulVec, dotProduct_zero]
    simp_rw [this]
    rw [Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ _)]
  set f := ((2:ℝ) • specProj M θ - 1) *ᵥ y - z with hf
  set Y : Fin d → ℝ := fun k => e k ⬝ᵥ y with hY
  set Z : Fin d → ℝ := fun k => e k ⬝ᵥ z with hZ
  have hfk : ∀ k, e k ⬝ᵥ f = (if θ ≤ lam k then 2 * Y k else 0) - Y k - Z k := by
    intro k
    simp only [hf, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hPi, hY, hZ]
    split_ifs <;> ring
  have hff : f ⬝ᵥ f = (∑ k, if θ ≤ lam k then (Z k - Y k) ^ 2 else 0) +
      (∑ k, if θ ≤ lam k then 0 else (Z k + Y k) ^ 2) := by
    rw [hpars, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfk]
    split_ifs <;> ring
  -- Bound A
  set A' := ∑ k, if θ ≤ lam k then 0 else (Z k + Y k) ^ 2 with hA'
  have hA : A' ≤ θ := by
    set u := z + y with hu
    set w := u - specProj M θ *ᵥ u with hw
    have hwk : ∀ k, e k ⬝ᵥ w = if θ ≤ lam k then 0 else Z k + Y k := by
      intro k
      simp only [hw, hu, dotProduct_sub, hPi, dotProduct_add, hY, hZ]
      split_ifs <;> ring
    have huw : u ⬝ᵥ w = A' := by
      rw [hpars]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hwk]
      simp only [hu, dotProduct_add, hY, hZ]
      split_ifs <;> ring
    have hwMw_le : w ⬝ᵥ (M *ᵥ w) ≤ θ * A' := by
      rw [hquad2, hA', Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hwk]
      split_ifs with h
      · simp
      · replace h := not_le.mp h
        have := sq_nonneg (Z k + Y k)
        nlinarith
    have hwMw_ge : A' ^ 2 ≤ w ⬝ᵥ (M *ᵥ w) := by
      rw [hquad, ← huw]
      have : (u ⬝ᵥ w) = c i0 ⬝ᵥ w := by rw [hc]
      rw [this]
      exact Finset.single_le_sum (f := fun i => (c i ⬝ᵥ w) ^ 2) (fun i _ => sq_nonneg _) hi0
    have hA'nn : 0 ≤ A' := Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    nlinarith
  -- Bound B
  set B' := ∑ k, if θ ≤ lam k then (Z k - Y k) ^ 2 else 0 with hB'
  have hB : B' ≤ θ⁻¹ * ∑ i ∈ s, ((z - y) ⬝ᵥ c i) ^ 2 := by
    set v := z - y with hv
    have hvk : ∀ k, e k ⬝ᵥ v = Z k - Y k := by
      intro k; simp only [hv, dotProduct_sub, hY, hZ]
    have h1 : θ * B' ≤ v ⬝ᵥ (M *ᵥ v) := by
      rw [hquad2, hB', Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [hvk]
      split_ifs with h
      · have := sq_nonneg (Z k - Y k); nlinarith
      · have := hlam_nn k; simp only [mul_zero]; positivity
    have h2 : v ⬝ᵥ (M *ᵥ v) = ∑ i ∈ s, ((z - y) ⬝ᵥ c i) ^ 2 := by
      rw [hquad]
      refine Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm]
    rw [h2] at h1
    calc B' = θ⁻¹ * (θ * B') := by field_simp
      _ ≤ θ⁻¹ * ∑ i ∈ s, ((z - y) ⬝ᵥ c i) ^ 2 := by gcongr
  rw [hff]
  linarith

end P2M_68ea8ee8

theorem solution {A : Type} [Fintype A] {m s q t d : ℕ}
    (G : RotGraph A (Fin m → ZMod 2)) (u : Fin q → Inner m s) (x : WIdx G u t → Fin d → ℝ)
    (ρ : ℝ) (hρ : 0 < ρ) (a : A) (w : WIdx G u t) (hw : w ∈ fromW G u t a) :
    (figure3T G u x ρ a *ᵥ x (tailW G u t w) - x w) ⬝ᵥ (figure3T G u x ρ a *ᵥ x (tailW G u t w) - x w)
      ≤ thetaOp ρ t + (thetaOp ρ t)⁻¹ * ∑ w' ∈ fromW G u t a,
          ((x w - x (tailW G u t w)) ⬝ᵥ (x w' + x (tailW G u t w'))) ^ 2 := by
  have hθ : 0 < thetaOp ρ t := by unfold thetaOp; positivity
  exact P2M_68ea8ee8.key (fromW G u t a) (fun w' => x w' + x (tailW G u t w')) w hw
    (thetaOp ρ t) hθ (x (tailW G u t w)) (x w) rfl
