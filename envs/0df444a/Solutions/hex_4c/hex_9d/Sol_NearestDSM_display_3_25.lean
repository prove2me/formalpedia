-- Prove2me | solution 1 for NearestDSM.display_3_25
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T21:59:43.374583+00:00
-- url     : https://prove2.me/submissions/02132030-7e9b-4821-8793-6c5f4ec6376b

import Mathlib
import Definitions.hex_87.hex_69.Def_NearestDSM_Fres
import Definitions.hex_e1.hex_62.Def_NearestDSM_jacSet
import Definitions.hex_f3.hex_8e.Def_NearestDSM_solSet
import Definitions.hex_cd.hex_36.Def_NearestDSM_IsMaximalM
import Theorems.hex_38.hex_c2.Thm_NearestDSM_lemma_3_3
import Theorems.hex_68.hex_51.Thm_NearestDSM_corollary_3_11

open Matrix NearestDSM

private lemma abs_transpose_Amat_mulVec_le {n : ℕ} (w : Dual n) (a b : Fin (n + 1)) :
    |((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b)| ≤ 2 * ‖w‖ := by
  have hsum : ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b) =
      (∑ j : Fin (n + 1), (if b = j then (1 : ℝ) else 0) * w (Sum.inl j)) +
        ∑ r : Fin n, (if a = Fin.castSucc r then (1 : ℝ) else 0) * w (Sum.inr r) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type, Amat,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have h1 : (∑ j : Fin (n + 1), (if b = j then (1 : ℝ) else 0) * w (Sum.inl j)) =
      w (Sum.inl b) := by simp [ite_mul]
  have h2 : |∑ r : Fin n, (if a = Fin.castSucc r then (1 : ℝ) else 0) * w (Sum.inr r)| ≤
      ‖w‖ := by
    by_cases hex : ∃ r₀ : Fin n, a = Fin.castSucc r₀
    · obtain ⟨r₀, rfl⟩ := hex
      have hite : (∑ r : Fin n, (if Fin.castSucc r₀ = Fin.castSucc r then (1 : ℝ) else 0) *
          w (Sum.inr r)) = w (Sum.inr r₀) := by simp [Fin.castSucc_inj, ite_mul]
      rw [hite]; exact PiLp.norm_apply_le w (Sum.inr r₀)
    · have hzero : (∑ r : Fin n, (if a = Fin.castSucc r then (1 : ℝ) else 0) * w (Sum.inr r)) =
          0 := Finset.sum_eq_zero fun r _ => by rw [if_neg (fun h => hex ⟨r, h⟩), zero_mul]
      rw [hzero, abs_zero]; exact norm_nonneg w
  rw [hsum, h1]
  calc |w (Sum.inl b) + ∑ r : Fin n, (if a = Fin.castSucc r then (1 : ℝ) else 0) * w (Sum.inr r)|
      ≤ |w (Sum.inl b)| + |∑ r : Fin n, (if a = Fin.castSucc r then (1 : ℝ) else 0) * w (Sum.inr r)| :=
        abs_add_le _ _
    _ ≤ ‖w‖ + ‖w‖ := add_le_add (PiLp.norm_apply_le w (Sum.inl b)) h2
    _ = 2 * ‖w‖ := (two_mul ‖w‖).symm

private lemma finite_extremePoints_solSet {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (Set.extremePoints ℝ (solSet Xh)).Finite := by
  classical
  obtain ⟨yt, hsol⟩ := NearestDSM.lemma_3_3 Xh
  rw [hsol]
  refine Set.Finite.of_injOn (f := fun y (p : Fin (n + 1) × Fin (n + 1)) =>
      decide (0 ≤ Ymat Xh y p.1 p.2))
    (Set.mapsTo_univ _ _) (fun y₁ hy₁ y₂ hy₂ hdec => ?_) Set.finite_univ
  have hiff : ∀ a b, 0 ≤ Ymat Xh y₁ a b ↔ 0 ≤ Ymat Xh y₂ a b := fun a b => by
    simpa only [decide_eq_decide] using congrFun hdec (a, b)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun a b => if 0 ≤ Ymat Xh y₁ a b then 1 else 0
  have hM_max : IsMaximalM Xh y₁ M :=
    ⟨fun a b => ⟨fun h => if_pos h.le, fun h => by simp [M, h], fun h => if_neg h.not_ge⟩,
      fun a b h => if_pos h⟩
  have hdet : (Vmat M).det ≠ 0 := (NearestDSM.corollary_3_11 Xh yt y₁ hy₁).2 M hM_max
  have hXeq : Xmat Xh y₁ = Xmat Xh y₂ := hy₁.1.trans hy₂.1.symm
  have hdiag : Matrix.diagonal (fun p : Fin (n + 1) × Fin (n + 1) => M p.1 p.2) *ᵥ
      ((Amat n)ᵀ *ᵥ WithLp.ofLp (y₁ - y₂)) = 0 := by
    ext ⟨a, b⟩
    rw [Matrix.mulVec_diagonal, Pi.zero_apply]
    by_cases h1 : 0 ≤ Ymat Xh y₁ a b
    · have h2 : 0 ≤ Ymat Xh y₂ a b := (hiff a b).mp h1
      have hXab := congrFun (congrFun hXeq a) b
      rw [Xmat, Xmat, max_eq_left h1, max_eq_left h2, Ymat, Ymat] at hXab
      have hmul : ((Amat n)ᵀ *ᵥ WithLp.ofLp (y₁ - y₂)) (a, b) = 0 := by
        rw [WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]; linarith
      rw [hmul, mul_zero]
    · simp only [M, if_neg h1, zero_mul]
  have hVmul : Vmat M *ᵥ WithLp.ofLp (y₁ - y₂) = 0 := by
    rw [Vmat, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_zero]
  have hzero : WithLp.ofLp (y₁ - y₂) = 0 := by
    have h := congrArg ((Vmat M)⁻¹ *ᵥ ·) hVmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact sub_eq_zero.mp (by ext k; exact congrFun hzero k)

private lemma exists_ball_fres_exact {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (ys : Dual n) :
    ∃ ρ > (0 : ℝ), ∀ y : Dual n, ‖y - ys‖ < ρ → ∀ V ∈ jacSet Xh y,
      Fres Xh ys - Fres Xh y - WithLp.toLp 2 (V *ᵥ WithLp.ofLp (ys - y)) = 0 := by
  classical
  let S : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p => Ymat Xh ys p.1 p.2 ≠ 0
  have hρ_ex : ∃ ρ > (0 : ℝ), ∀ y : Dual n, ‖y - ys‖ < ρ → ∀ a b,
      Ymat Xh ys a b ≠ 0 → |Ymat Xh y a b - Ymat Xh ys a b| < |Ymat Xh ys a b| := by
    by_cases hS : S.Nonempty
    · let m : ℝ := S.inf' hS fun p => |Ymat Xh ys p.1 p.2|
      refine ⟨m / 2, half_pos ((Finset.lt_inf'_iff hS).mpr fun p hp =>
        abs_pos.mpr (Finset.mem_filter.mp hp).2), fun y hy a b hnz => ?_⟩
      have hmem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      have hm_le := Finset.inf'_le (fun p : Fin (n + 1) × Fin (n + 1) => |Ymat Xh ys p.1 p.2|) hmem
      have hdiff : |Ymat Xh y a b - Ymat Xh ys a b| ≤ 2 * ‖y - ys‖ := by
        have heq : Ymat Xh y a b - Ymat Xh ys a b = ((Amat n)ᵀ *ᵥ WithLp.ofLp (y - ys)) (a, b) := by
          simp only [Ymat, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]; ring
        rw [heq]; exact abs_transpose_Amat_mulVec_le (y - ys) a b
      exact hdiff.trans_lt (by linarith)
    · exact ⟨1, zero_lt_one, fun _ _ a b hnz =>
        False.elim (hS ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩⟩)⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := hρ_ex
  refine ⟨ρ, hρ_pos, fun y hy V hV => ?_⟩
  obtain ⟨M, hM, rfl⟩ := hV
  have hvec :
      ((fun p : Fin (n + 1) × Fin (n + 1) => Xmat Xh ys p.1 p.2) -
        (fun p : Fin (n + 1) × Fin (n + 1) => Xmat Xh y p.1 p.2)) -
        Matrix.diagonal (fun p : Fin (n + 1) × Fin (n + 1) => M p.1 p.2) *ᵥ
          ((Amat n)ᵀ *ᵥ WithLp.ofLp (ys - y)) = 0 := by
    ext ⟨a, b⟩
    rw [Pi.zero_apply, Pi.sub_apply, Pi.sub_apply, Matrix.mulVec_diagonal]
    have hYdiff : ((Amat n)ᵀ *ᵥ WithLp.ofLp (ys - y)) (a, b) = Ymat Xh ys a b - Ymat Xh y a b := by
      simp only [Ymat, WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply]; ring
    rw [hYdiff]
    rcases lt_trichotomy (Ymat Xh ys a b) 0 with hneg | hzero | hpos
    · have hy_neg : Ymat Xh y a b < 0 := by
        linarith [(abs_lt.mp (abs_of_neg hneg ▸ hρ y hy a b hneg.ne)).2]
      simp [Xmat, max_eq_right hneg.le, max_eq_right hy_neg.le, (hM a b).2.2 hy_neg]
    · simp only [Xmat, hzero, max_self, zero_sub]
      rcases lt_trichotomy (Ymat Xh y a b) 0 with hy_neg | hy_zero | hy_pos
      · simp [max_eq_right hy_neg.le, (hM a b).2.2 hy_neg]
      · simp [hy_zero]
      · simp [max_eq_left hy_pos.le, (hM a b).1 hy_pos]
    · have hy_pos : 0 < Ymat Xh y a b := by
        linarith [(abs_lt.mp (abs_of_pos hpos ▸ hρ y hy a b hpos.ne')).1]
      simp [Xmat, max_eq_left hpos.le, max_eq_left hy_pos.le, (hM a b).1 hy_pos]
  have hmul : (Amat n *ᵥ (fun p => Xmat Xh ys p.1 p.2) - 1) -
      (Amat n *ᵥ (fun p => Xmat Xh y p.1 p.2) - 1) - Vmat M *ᵥ WithLp.ofLp (ys - y) = 0 := by
    rw [sub_sub_sub_cancel_right, ← Matrix.mulVec_sub, Vmat, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub, hvec, Matrix.mulVec_zero]
  change WithLp.toLp 2 (Amat n *ᵥ (fun p => Xmat Xh ys p.1 p.2) - 1) -
      WithLp.toLp 2 (Amat n *ᵥ (fun p => Xmat Xh y p.1 p.2) - 1) -
      WithLp.toLp 2 (Vmat M *ᵥ WithLp.ofLp (ys - y)) = 0
  rw [← WithLp.toLp_sub, ← WithLp.toLp_sub, hmul, WithLp.toLp_zero]

theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    ∀ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ ys ∈ Set.extremePoints ℝ (solSet Xh), ∀ y : Dual n,
      ‖y - ys‖ < ε → ∀ V ∈ jacSet Xh y,
        ‖Fres Xh ys - Fres Xh y - WithLp.toLp 2 (V *ᵥ WithLp.ofLp (ys - y))‖ ≤
          η * ‖ys - y‖ ^ 2 := by
  classical
  intro η hη
  have hfin := finite_extremePoints_solSet Xh
  let Ef : Finset (Dual n) := hfin.toFinset
  choose ρ hρ_pos hρ_eq using fun ys : Dual n => exists_ball_fres_exact Xh ys
  by_cases hEf : Ef.Nonempty
  · refine ⟨Ef.inf' hEf ρ, (Finset.lt_inf'_iff hEf).mpr fun ys _ => hρ_pos ys,
      fun ys hys y hy V hV => ?_⟩
    rw [hρ_eq ys y (hy.trans_le (Finset.inf'_le ρ (hfin.mem_toFinset.mpr hys))) V hV, norm_zero]
    exact mul_nonneg hη.le (sq_nonneg _)
  · refine ⟨1, zero_lt_one, fun ys hys => False.elim (hEf ⟨ys, hfin.mem_toFinset.mpr hys⟩)⟩
