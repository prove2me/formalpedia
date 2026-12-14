-- Prove2me | solution 1 for SuperPolyak.proposition_4_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:45:35.149934+00:00
-- url     : https://prove2.me/submissions/82fff746-6af0-452b-ab3e-03fe1b571012

import Mathlib
import Definitions.hex_1f.hex_9c.Def_SuperPolyak_bundleMatrix

open SuperPolyak

namespace P2M_7276dc94

open scoped InnerProductSpace RealInnerProductSpace

variable {d : ℕ}

lemma bundleLin_apply (v : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin m) : bundleLin v m x j = ⟪v j, x⟫_ℝ := by
  simp [bundleLin, bundleMatrix, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]

lemma adjoint_bundleLin_apply (v : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    LinearMap.adjoint (bundleLin v m) y = ∑ j : Fin m, y j • v j := by
  apply ext_inner_left ℝ
  intro x
  rw [LinearMap.adjoint_inner_right, inner_sum]
  simp only [inner_smul_right, PiLp.inner_apply, bundleLin_apply]
  apply Finset.sum_congr rfl
  intro j _
  simp [mul_comm]

/-- `Good v m σ`: the rows `v 0, …, v (m-1)` satisfy `σ ‖y‖ ≤ ‖∑ y_j v_j‖` (squared form). -/
def Good (v : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (σ : ℝ) : Prop :=
  ∀ y : Fin m → ℝ, σ ^ 2 * ∑ j, y j ^ 2 ≤ ‖∑ j : Fin m, y j • v j‖ ^ 2

lemma good_one (v : ℕ → EuclideanSpace ℝ (Fin d)) : Good v 1 ‖v 0‖ := by
  intro y
  simp [norm_smul, mul_pow, mul_comm]

lemma mem_orth_ker (v : ℕ → EuclideanSpace ℝ (Fin d)) (m j : ℕ) (hj : j < m) :
    v j ∈ (LinearMap.ker (bundleLin v m))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [LinearMap.mem_ker] at hu
  have h := congrArg (fun z : EuclideanSpace ℝ (Fin m) => z ⟨j, hj⟩) hu
  simp only [bundleLin_apply] at h
  rw [real_inner_comm]
  simpa using h

lemma key_ineq (σ α L p q R W S : ℝ) (hσ : 0 ≤ σ) (hσL : σ ≤ L) (hα : 0 < α) (hαW : α ≤ W)
    (hRW : R ^ 2 + W ^ 2 ≤ L ^ 2) (hq : 0 ≤ q) (hp : 0 ≤ p) (hR : 0 ≤ R)
    (hS : σ ^ 2 * S ≤ p ^ 2) (hS0 : 0 ≤ S) :
    (σ * (α / (L * Real.sqrt 2))) ^ 2 * (S + q ^ 2) ≤ (p - q * R) ^ 2 + q ^ 2 * W ^ 2 := by
  have hW : 0 ≤ W := le_trans hα.le hαW
  have hL : α ≤ L := by nlinarith
  have hLpos : 0 < L := lt_of_lt_of_le hα hL
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : (σ * (α / (L * Real.sqrt 2))) ^ 2 = σ ^ 2 * α ^ 2 / (2 * L ^ 2) := by
    rw [mul_pow, div_pow, mul_pow, hsq2]
    ring
  rw [hc]
  set D := 2 * L ^ 2 - α ^ 2 with hD
  have hDpos : 0 < D := by nlinarith
  -- main polynomial inequality
  have hmain : α ^ 2 * p ^ 2 + α ^ 2 * L ^ 2 * q ^ 2 ≤
      2 * L ^ 2 * ((p - q * R) ^ 2 + q ^ 2 * W ^ 2) := by
    have hbr : 0 ≤ D * (2 * W ^ 2 - α ^ 2) - 2 * α ^ 2 * R ^ 2 := by
      have e : D * (2 * W ^ 2 - α ^ 2) - 2 * α ^ 2 * R ^ 2 =
          4 * L ^ 2 * (W ^ 2 - α ^ 2) + α ^ 4 + 2 * α ^ 2 * (L ^ 2 - W ^ 2 - R ^ 2) := by
        rw [hD]; ring
      rw [e]
      have h1 : 0 ≤ W ^ 2 - α ^ 2 := by nlinarith
      have h2 : 0 ≤ L ^ 2 - W ^ 2 - R ^ 2 := by linarith
      positivity
    have hid : D * (2 * L ^ 2 * ((p - q * R) ^ 2 + q ^ 2 * W ^ 2) -
        (α ^ 2 * p ^ 2 + α ^ 2 * L ^ 2 * q ^ 2)) =
        (D * p - 2 * L ^ 2 * q * R) ^ 2 +
          L ^ 2 * q ^ 2 * (D * (2 * W ^ 2 - α ^ 2) - 2 * α ^ 2 * R ^ 2) := by
      rw [hD]; ring
    have hnn : 0 ≤ D * (2 * L ^ 2 * ((p - q * R) ^ 2 + q ^ 2 * W ^ 2) -
        (α ^ 2 * p ^ 2 + α ^ 2 * L ^ 2 * q ^ 2)) := by
      rw [hid]; positivity
    linarith [(mul_nonneg_iff_of_pos_left hDpos).mp hnn]
  -- the two easy comparisons
  have h1 : σ ^ 2 * α ^ 2 / (2 * L ^ 2) * S ≤ α ^ 2 * p ^ 2 / (2 * L ^ 2) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have h2 : σ ^ 2 * α ^ 2 / (2 * L ^ 2) * q ^ 2 ≤ α ^ 2 * L ^ 2 * q ^ 2 / (2 * L ^ 2) := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : σ ^ 2 ≤ L ^ 2 := by nlinarith
    have : 0 ≤ α ^ 2 * q ^ 2 := by positivity
    nlinarith
  have h3 : α ^ 2 * p ^ 2 / (2 * L ^ 2) + α ^ 2 * L ^ 2 * q ^ 2 / (2 * L ^ 2) ≤
      (p - q * R) ^ 2 + q ^ 2 * W ^ 2 := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    linarith
  calc σ ^ 2 * α ^ 2 / (2 * L ^ 2) * (S + q ^ 2)
      = σ ^ 2 * α ^ 2 / (2 * L ^ 2) * S + σ ^ 2 * α ^ 2 / (2 * L ^ 2) * q ^ 2 := by ring
    _ ≤ _ := by linarith


lemma good_step (v : ℕ → EuclideanSpace ℝ (Fin d)) (m : ℕ) (σ α L : ℝ) (hσ : 0 ≤ σ)
    (hσL : σ ≤ L) (hα : 0 < α) (hG : Good v m σ)
    (hP : α ≤ ‖(LinearMap.ker (bundleLin v m)).starProjection (v m)‖)
    (hL : ‖v m‖ ≤ L) :
    Good v (m + 1) (σ * (α / (L * Real.sqrt 2))) := by
  intro y
  set K := LinearMap.ker (bundleLin v m) with hK
  set w := K.starProjection (v m) with hw
  set r := v m - w with hr
  set X := ∑ j : Fin m, y (Fin.castSucc j) • v j with hX
  set t := y (Fin.last m) with ht
  have hsum : ∑ j : Fin (m + 1), y j • v j = (X + t • r) + t • w := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hX, ht, hr]
    rw [smul_sub]
    abel
  have hsq : ∑ j : Fin (m + 1), y j ^ 2 = ∑ j : Fin m, y (Fin.castSucc j) ^ 2 + t ^ 2 :=
    Fin.sum_univ_castSucc _
  have hwK : w ∈ K := K.starProjection_apply_mem _
  have hrK : r ∈ Kᗮ := K.sub_starProjection_mem_orthogonal _
  have hXK : X ∈ Kᗮ := by
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (mem_orth_ker v m j j.2)
  have h1 : ⟪X + t • r, t • w⟫_ℝ = 0 := by
    have hmem : X + t • r ∈ Kᗮ := Submodule.add_mem _ hXK (Submodule.smul_mem _ _ hrK)
    exact Submodule.inner_left_of_mem_orthogonal (Submodule.smul_mem _ _ hwK) hmem
  have h2 : ⟪r, w⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal hwK hrK
  have hpy1 : ‖X + t • r + t • w‖ ^ 2 = ‖X + t • r‖ ^ 2 + ‖t • w‖ ^ 2 := by
    rw [norm_add_sq_real, h1]; ring
  have hpy2 : ‖r‖ ^ 2 + ‖w‖ ^ 2 = ‖v m‖ ^ 2 := by
    have : v m = r + w := by rw [hr]; abel
    rw [this, norm_add_sq_real, h2]; ring
  have htri : (‖X‖ - |t| * ‖r‖) ^ 2 ≤ ‖X + t • r‖ ^ 2 := by
    have ha := abs_norm_sub_norm_le X (-(t • r))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs] at ha
    rw [sq_le_sq, abs_norm]
    exact ha
  rw [hsum, hsq, hpy1, norm_smul, Real.norm_eq_abs]
  have e : (|t| * ‖w‖) ^ 2 = t ^ 2 * ‖w‖ ^ 2 := by rw [mul_pow, sq_abs]
  rw [e]
  have hRW : ‖r‖ ^ 2 + ‖w‖ ^ 2 ≤ L ^ 2 := by
    rw [hpy2]
    have : 0 ≤ ‖v m‖ := norm_nonneg _
    nlinarith
  have hk := key_ineq σ α L ‖X‖ |t| ‖r‖ ‖w‖ (∑ j : Fin m, y (Fin.castSucc j) ^ 2) hσ hσL hα hP
    hRW (abs_nonneg t) (norm_nonneg _) (norm_nonneg _) (hG _) (by positivity)
  rw [sq_abs] at hk
  linarith


lemma good_all (v : ℕ → EuclideanSpace ℝ (Fin d)) {α L : ℝ} (i : ℕ) (hα : 0 < α)
    (hP : ∀ j ≤ i, α ≤ ‖(LinearMap.ker (bundleLin v j)).starProjection (v j)‖)
    (hL : ∀ j ≤ i, ‖v j‖ ≤ L) :
    ∀ m, m ≤ i → Good v (m + 1) (‖v 0‖ * (α / (L * Real.sqrt 2)) ^ m) := by
  have hαL : α ≤ L := le_trans (hP 0 (Nat.zero_le _))
    (le_trans (Submodule.norm_starProjection_apply_le _ _) (hL 0 (Nat.zero_le _)))
  have hLpos : 0 < L := lt_of_lt_of_le hα hαL
  have hc0 : 0 ≤ α / (L * Real.sqrt 2) := by positivity
  have hc1 : α / (L * Real.sqrt 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 1 ≤ Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  intro m
  induction m with
  | zero => intro _; simpa using good_one v
  | succ m ih =>
    intro hm
    have hG := ih (by omega)
    have hσ0 : 0 ≤ ‖v 0‖ * (α / (L * Real.sqrt 2)) ^ m := by positivity
    have hσL : ‖v 0‖ * (α / (L * Real.sqrt 2)) ^ m ≤ L := by
      calc _ ≤ ‖v 0‖ * 1 := by
            apply mul_le_mul_of_nonneg_left (pow_le_one₀ hc0 hc1) (norm_nonneg _)
        _ ≤ L := by simpa using hL 0 (Nat.zero_le _)
    have := good_step v (m + 1) _ α L hσ0 hσL hα hG (hP (m + 1) hm) (hL (m + 1) hm)
    rw [pow_succ, ← mul_assoc]
    exact this

end P2M_7276dc94

open P2M_7276dc94 in
open scoped InnerProductSpace RealInnerProductSpace in
theorem solution {d : ℕ} (v : ℕ → EuclideanSpace ℝ (Fin d)) {α L : ℝ} (i : ℕ)
    (hi : 1 ≤ i) (hα : 0 < α)
    (hP : ∀ j ≤ i, α ≤ ‖(LinearMap.ker (bundleLin v j)).starProjection (v j)‖)
    (hL : ∀ j ≤ i, ‖v j‖ ≤ L) :
    (bundleMatrix v (i + 1)).rank = i + 1 ∧
      min ‖v 0‖ 1 * (α / (L * Real.sqrt 2)) ^ i ≤ (bundleLin v (i + 1)).singularValues i := by
  set c := ‖v 0‖ * (α / (L * Real.sqrt 2)) ^ i with hc
  have hG : Good v (i + 1) c := good_all v i hα hP hL i le_rfl
  have hv0 : α ≤ ‖v 0‖ :=
    le_trans (hP 0 (Nat.zero_le _)) (Submodule.norm_starProjection_apply_le _ _)
  have hαL : α ≤ L := le_trans hv0 (hL 0 (Nat.zero_le _))
  have hLpos : 0 < L := lt_of_lt_of_le hα hαL
  have hv0pos : 0 < ‖v 0‖ := lt_of_lt_of_le hα hv0
  have hcpos : 0 < c := by positivity
  set T := bundleLin v (i + 1) with hT
  have hGa : ∀ y : EuclideanSpace ℝ (Fin (i + 1)), c * ‖y‖ ≤ ‖LinearMap.adjoint T y‖ := by
    intro y
    have h := hG (fun j => y j)
    rw [← adjoint_bundleLin_apply, ← EuclideanSpace.real_norm_sq_eq, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h
  have hinj : Function.Injective (LinearMap.adjoint T) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 := hGa y
    rw [hy, norm_zero] at h1
    have h2 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
    exact norm_le_zero_iff.mp h2
  have hrangeT : Module.finrank ℝ (LinearMap.range T) = i + 1 := by
    rw [← LinearMap.finrank_range_adjoint, LinearMap.finrank_range_of_inj hinj,
      finrank_euclideanSpace_fin]
  have hdi : i + 1 ≤ d := by
    have h1 := Submodule.finrank_le (LinearMap.range (LinearMap.adjoint T))
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [Matrix.rank_eq_finrank_range_toLin (bundleMatrix v (i + 1))
      (EuclideanSpace.basisFun (Fin (i + 1)) ℝ).toBasis (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
    exact hrangeT
  · have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hid : i < d := by omega
    have hσpos : 0 < T.singularValues i := by
      rw [LinearMap.singularValues_pos_iff_lt_finrank_range, hrangeT]; omega
    have hS := T.isSymmetric_adjoint_comp_self
    set lam := hS.eigenvalues hd ⟨i, hid⟩ with hlam
    have hsq : T.singularValues i ^ 2 = lam := T.sq_singularValues_of_lt hd hid
    have hlampos : 0 < lam := by rw [← hsq]; positivity
    set e := hS.eigenvectorBasis hd ⟨i, hid⟩ with he
    have hSe : LinearMap.adjoint T (T e) = lam • e := by
      have := hS.apply_eigenvectorBasis hd ⟨i, hid⟩
      rw [LinearMap.comp_apply] at this
      rw [this]
      rfl
    have hne : ‖e‖ = 1 := (hS.eigenvectorBasis hd).orthonormal.1 _
    have hee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hne]; norm_num
    have hTe : ‖T e‖ ^ 2 = lam := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, hSe, real_inner_smul_right,
        hee, mul_one]
    set y := lam⁻¹ • T e with hy
    have hTy : LinearMap.adjoint T y = e := by
      rw [hy, map_smul, hSe, smul_smul, inv_mul_cancel₀ hlampos.ne', one_smul]
    have h1 := hGa y
    rw [hTy, hne] at h1
    have h2 : (1 : ℝ) ≤ ‖T e‖ * ‖y‖ := by
      calc (1 : ℝ) = ⟪e, LinearMap.adjoint T y⟫_ℝ := by rw [hTy, hee]
        _ = ⟪T e, y⟫_ℝ := by rw [LinearMap.adjoint_inner_right]
        _ ≤ ‖T e‖ * ‖y‖ := real_inner_le_norm _ _
    have h3 : c ≤ ‖T e‖ := by nlinarith [norm_nonneg (T e), norm_nonneg y]
    have h4 : ‖T e‖ = T.singularValues i := by
      have : ‖T e‖ ^ 2 = T.singularValues i ^ 2 := by rw [hTe, hsq]
      exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp this
    have h5 : min ‖v 0‖ 1 * (α / (L * Real.sqrt 2)) ^ i ≤ c := by
      rw [hc]
      apply mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith
