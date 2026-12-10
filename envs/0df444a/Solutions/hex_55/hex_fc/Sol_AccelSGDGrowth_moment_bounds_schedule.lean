-- Prove2me | solution 1 for AccelSGDGrowth.moment_bounds_schedule
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:49:04.734638+00:00
-- url     : https://prove2.me/submissions/6ffc5146-7278-4d97-9db4-f86153d811bf

import Mathlib
import Definitions.hex_ae.hex_aa.Def_AccelSGDGrowth_TailDAMSetting
import Definitions.hex_b3.hex_e1.Def_AccelSGDGrowth_gapV
import Theorems.hex_70.hex_ca.Thm_AccelSGDGrowth_eq_4_7
import Theorems.hex_5a.hex_d8.Thm_AccelSGDGrowth_moment_integrability
import Theorems.hex_5f.hex_66.Thm_AccelSGDGrowth_theorem_4_1
import Theorems.hex_5e.hex_fa.Thm_AccelSGDGrowth_recursion_theorem_5_1

namespace AccelSGDGrowthMomBnd

open MeasureTheory AccelSGDGrowth

universe u

private lemma classF_grad_xstar_eq_zero {d : ℕ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar) :
    gradient f xstar = 0 := by
  have hL : 0 < L := hm.trans_le hmL
  let v := xstar - (1 / L) • gradient f xstar
  have hmin : f xstar ≤ f v := hxstar (Set.mem_univ v)
  have hsm := hf.2.1 xstar v
  have hdiff : v - xstar = -((1 / L) • gradient f xstar) := by dsimp only [v]; abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hsm
  have hc : -(1 / L * ‖gradient f xstar‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖gradient f xstar‖ ^ 2) =
      -(1 / (2 * L) * ‖gradient f xstar‖ ^ 2) := by
    field_simp [hL.ne']; ring
  have hle0 : 1 / (2 * L) * ‖gradient f xstar‖ ^ 2 ≤ 0 := by linarith
  have hsq0 : ‖gradient f xstar‖ ^ 2 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hle0 (show 0 ≤ 2 * L by positivity)
    have hl : 2 * L * (1 / (2 * L) * ‖gradient f xstar‖ ^ 2) = ‖gradient f xstar‖ ^ 2 := by
      field_simp [hL.ne']
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))

private lemma classF_grad_sq_le_L_sq {d : ℕ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f u‖ ^ 2 ≤ L ^ 2 * ‖u - xstar‖ ^ 2 := by
  have hL : 0 < L := hm.trans_le hmL
  have h0 : gradient f xstar = 0 := classF_grad_xstar_eq_zero hm hmL hf hxstar
  have hup : f u - f xstar ≤ L / 2 * ‖u - xstar‖ ^ 2 := by
    have hsm := hf.2.1 xstar u
    rw [h0, inner_zero_left] at hsm; linarith
  let v := u - (1 / L) • gradient f u
  have hmin : f xstar ≤ f v := hxstar (Set.mem_univ v)
  have hsm := hf.2.1 u v
  have hdiff : v - u = -((1 / L) • gradient f u) := by dsimp only [v]; abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow] at hsm
  have hc : -(1 / L * ‖gradient f u‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖gradient f u‖ ^ 2) =
      -(1 / (2 * L) * ‖gradient f u‖ ^ 2) := by
    field_simp [hL.ne']; ring
  have h1 : 1 / (2 * L) * ‖gradient f u‖ ^ 2 ≤ L / 2 * ‖u - xstar‖ ^ 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L by positivity)
  have hl : 2 * L * (1 / (2 * L) * ‖gradient f u‖ ^ 2) = ‖gradient f u‖ ^ 2 := by
    field_simp [hL.ne']
  have hr : 2 * L * (L / 2 * ‖u - xstar‖ ^ 2) = L ^ 2 * ‖u - xstar‖ ^ 2 := by ring
  linarith

private lemma classF_dist_sq_le_grad_sq {d : ℕ} {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ClassF m L f)
    {xstar : EuclideanSpace ℝ (Fin d)} (hxstar : IsMinOn f Set.univ xstar)
    (u : EuclideanSpace ℝ (Fin d)) :
    ‖u - xstar‖ ^ 2 ≤ 1 / m ^ 2 * ‖gradient f u‖ ^ 2 := by
  have h0 : gradient f xstar = 0 := classF_grad_xstar_eq_zero hm hmL hf hxstar
  have hlo : m / 2 * ‖u - xstar‖ ^ 2 ≤ f u - f xstar := by
    have hsc := hf.2.2 xstar u
    rw [h0, inner_zero_left] at hsc; linarith
  have hpl : f u - f xstar ≤ 1 / (2 * m) * ‖gradient f u‖ ^ 2 := by
    have hsc := hf.2.2 u xstar
    have hsq : 0 ≤ m / 2 * ‖(xstar - u) + (1 / m) • gradient f u‖ ^ 2 := by positivity
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, real_inner_comm (gradient f u) (xstar - u)] at hsq
    have h1 : m / 2 * (‖xstar - u‖ ^ 2 + 2 * (1 / m * inner ℝ (gradient f u) (xstar - u)) +
        (1 / m) ^ 2 * ‖gradient f u‖ ^ 2) =
        m / 2 * ‖xstar - u‖ ^ 2 + inner ℝ (gradient f u) (xstar - u) +
          1 / (2 * m) * ‖gradient f u‖ ^ 2 := by
      field_simp [hm.ne']
    linarith
  have h1 : m / 2 * ‖u - xstar‖ ^ 2 ≤ 1 / (2 * m) * ‖gradient f u‖ ^ 2 := hlo.trans hpl
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / m by positivity)
  have hl : 2 / m * (m / 2 * ‖u - xstar‖ ^ 2) = ‖u - xstar‖ ^ 2 := by field_simp [hm.ne']
  have hr : 2 / m * (1 / (2 * m) * ‖gradient f u‖ ^ 2) = 1 / m ^ 2 * ‖gradient f u‖ ^ 2 := by
    field_simp [hm.ne']
  linarith

private lemma norm_sq_weighted_sum_le {d : ℕ} (s : Finset ℕ) (w : ℕ → ℝ)
    (v : ℕ → EuclideanSpace ℝ (Fin d))
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i ≤ 1) :
    ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ ∑ i ∈ s, ‖v i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, w i • v i‖ ≤ ∑ i ∈ s, w i * ‖v i‖ := by
    calc ‖∑ i ∈ s, w i • v i‖
        ≤ ∑ i ∈ s, ‖w i • v i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, w i * ‖v i‖ := Finset.sum_congr rfl fun i hi => by
          rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
  have hcs : (∑ i ∈ s, w i * ‖v i‖) ^ 2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * ‖v i‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * ‖v i‖)
    have h1 : ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖v i‖) = ∑ i ∈ s, w i * ‖v i‖ :=
      Finset.sum_congr rfl fun i hi => by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
    have h2 : ∑ i ∈ s, Real.sqrt (w i) ^ 2 = ∑ i ∈ s, w i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hw i hi)
    have h3 : ∑ i ∈ s, (Real.sqrt (w i) * ‖v i‖) ^ 2 = ∑ i ∈ s, w i * ‖v i‖ ^ 2 :=
      Finset.sum_congr rfl fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [h1, h2, h3] at h
    exact h
  have hwi_le1 : ∀ i ∈ s, w i ≤ 1 := fun i hi =>
    (Finset.single_le_sum hw hi).trans hsum
  have hterm : ∑ i ∈ s, w i * ‖v i‖ ^ 2 ≤ ∑ i ∈ s, ‖v i‖ ^ 2 :=
    Finset.sum_le_sum fun i hi => by nlinarith [hwi_le1 i hi, sq_nonneg ‖v i‖]
  have hnn1 : 0 ≤ ∑ i ∈ s, w i * ‖v i‖ := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (norm_nonneg _)
  have hnn2 : 0 ≤ ∑ i ∈ s, w i * ‖v i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsq1 : ‖∑ i ∈ s, w i • v i‖ ^ 2 ≤ (∑ i ∈ s, w i * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc ‖∑ i ∈ s, w i • v i‖ ^ 2
      ≤ (∑ i ∈ s, w i * ‖v i‖) ^ 2 := hsq1
    _ ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * ‖v i‖ ^ 2) := hcs
    _ ≤ 1 * (∑ i ∈ s, w i * ‖v i‖ ^ 2) := mul_le_mul_of_nonneg_right hsum hnn2
    _ = ∑ i ∈ s, w i * ‖v i‖ ^ 2 := one_mul _
    _ ≤ ∑ i ∈ s, ‖v i‖ ^ 2 := hterm

private lemma norm_sq_add3_le {d : ℕ} (a b c : EuclideanSpace ℝ (Fin d)) :
    ‖a + b + c‖ ^ 2 ≤ 3 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by linarith [norm_add_le (a + b) c, norm_add_le a b]
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma scheduleR_pos {m L δ α : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ) (k : ℕ)
    (hk : 1 ≤ k) : 0 < scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α k := by
  have hL : 0 < L := hm.trans_le hmL
  unfold scheduleR
  split_ifs
  · positivity
  · have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have : 0 < Real.sqrt (m * L) := Real.sqrt_pos.mpr (mul_pos hm hL)
    positivity

private lemma sqrt_mul_scheduleR_le_half {m L δ α : ℝ} (hm : 0 < m) (hmL : m ≤ L) (hδ : 0 ≤ δ)
    (k : ℕ) (hk : 2 ≤ k) :
    Real.sqrt (m * L) * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α k ≤ 1 / 2 := by
  have hL : 0 < L := hm.trans_le hmL
  have hsq : Real.sqrt (m * L) ≤ L := by
    calc Real.sqrt (m * L) ≤ Real.sqrt (L * L) := Real.sqrt_le_sqrt (by nlinarith)
      _ = L := Real.sqrt_mul_self hL.le
  unfold scheduleR
  split_ifs
  · have hden : 0 < 2 * L * (1 + δ) := by positivity
    rw [mul_one_div, div_le_div_iff₀ hden two_pos]
    nlinarith
  · have hrt : 0 < Real.sqrt (m * L) := Real.sqrt_pos.mpr (mul_pos hm hL)
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have heq : Real.sqrt (m * L) * (1 / (Real.sqrt (m * L) * (k : ℝ))) = 1 / (k : ℝ) := by
      field_simp [hrt.ne', hk_pos.ne']
    rw [heq]
    exact one_div_le_one_div_of_le two_pos hk2

private lemma z_eq_neg_sum {d : ℕ} {m : ℝ} (hm : 0 < m) {a η : ℕ → ℝ}
    (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) {x y z g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsDAMPlusRun m a η x y z g) :
    ∀ j : ℕ, z (j + 1) = -(∑ i ∈ Finset.Icc 1 j, a i • g i) := by
  intro j
  induction j with
  | zero =>
    have hz1 : z 1 = 0 :=
      ((eq_4_7 hm a x 1 le_rfl (fun i hi => ha i (Finset.mem_Icc.mp hi).1)).2.2
        rfl (y 1) (z 1)).mp (hrun 1 le_rfl).1
    simp [hz1]
  | succ n ih =>
    have hstep := (hrun (n + 1) (by omega)).2.1
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hstep, ih, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    abel

private lemma delta_succ_bound {d : ℕ} {m : ℝ} (hm : 0 < m) {a η : ℕ → ℝ}
    (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k) {x y z g : ℕ → EuclideanSpace ℝ (Fin d)}
    (hrun : IsDAMPlusRun m a η x y z g) (xstar : EuclideanSpace ℝ (Fin d))
    (k : ℕ) (hk : 1 ≤ k) (hrat_le : a (k + 1) / cumWeight a (k + 1) ≤ 1 / 2) :
    ‖x (k + 1) - xstar‖ ^ 2 ≤
      12 * ‖x k - xstar‖ ^ 2 + 12 * η k ^ 2 * ‖g k‖ ^ 2 +
        (6 / m ^ 2) * ∑ i ∈ Finset.Icc 1 k, ‖g i‖ ^ 2 +
        6 * ∑ i ∈ Finset.Icc 1 k, ‖x i - xstar‖ ^ 2 := by
  have hk1 : 1 ≤ k + 1 := by omega
  have ha_all : ∀ i ∈ Finset.Icc 1 (k + 1), 0 < a i := fun i hi => ha i (Finset.mem_Icc.mp hi).1
  have hAk1 : 0 < cumWeight a (k + 1) := by
    unfold cumWeight
    exact Finset.sum_pos ha_all ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩⟩
  have hAk_eq : cumWeight a (k + 1) = cumWeight a k + a (k + 1) := by
    unfold cumWeight
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  have hAk_nn : 0 ≤ cumWeight a k := by
    unfold cumWeight; exact Finset.sum_nonneg fun i hi => (ha i (Finset.mem_Icc.mp hi).1).le
  have hak1 : 0 < a (k + 1) := ha (k + 1) hk1
  have hr_nn : 0 ≤ a (k + 1) / cumWeight a (k + 1) := div_nonneg hak1.le hAk1.le
  have hrho_le : cumWeight a k / cumWeight a (k + 1) ≤ 1 := by
    rw [div_le_one hAk1]; linarith
  have hrho_nn : 0 ≤ cumWeight a k / cumWeight a (k + 1) := div_nonneg hAk_nn hAk1.le
  obtain ⟨_, _, _, hgrad, _⟩ := (eq_4_7 hm a x (k + 1) hk1 ha_all).1 (z (k + 1)) _ rfl
  have h46a := (hrun (k + 1) hk1).1
  simp only [Nat.add_sub_cancel] at h46a
  rw [hgrad] at h46a
  have hsum_w : ∑ i ∈ Finset.Icc 1 (k + 1), a i / cumWeight a (k + 1) = 1 := by
    rw [← Finset.sum_div]; exact div_self hAk1.ne'
  have hu_shift :
      (1 / (cumWeight a (k + 1) * m)) • (z (k + 1) + m • ∑ i ∈ Finset.Icc 1 (k + 1), a i • x i) - xstar =
      (1 / (cumWeight a (k + 1) * m)) • z (k + 1) +
        ∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • (x i - xstar) +
        (a (k + 1) / cumWeight a (k + 1)) • (x (k + 1) - xstar) := by
    have h1 : (1 / (cumWeight a (k + 1) * m)) • (m • ∑ i ∈ Finset.Icc 1 (k + 1), a i • x i) =
        ∑ i ∈ Finset.Icc 1 (k + 1), (a i / cumWeight a (k + 1)) • x i := by
      rw [smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; field_simp [hAk1.ne', hm.ne']
    have h2 : xstar = ∑ i ∈ Finset.Icc 1 (k + 1), (a i / cumWeight a (k + 1)) • xstar := by
      rw [← Finset.sum_smul, hsum_w, one_smul]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [smul_add, h1]
    calc (1 / (cumWeight a (k + 1) * m)) • z (k + 1) +
            ∑ i ∈ Finset.Icc 1 (k + 1), (a i / cumWeight a (k + 1)) • x i - xstar
        = (1 / (cumWeight a (k + 1) * m)) • z (k + 1) +
            (∑ i ∈ Finset.Icc 1 (k + 1), (a i / cumWeight a (k + 1)) • x i -
              ∑ i ∈ Finset.Icc 1 (k + 1), (a i / cumWeight a (k + 1)) • xstar) := by
          nth_rw 1 [h2]; abel
      _ = (1 / (cumWeight a (k + 1) * m)) • z (k + 1) +
            ∑ i ∈ Finset.Icc 1 (k + 1), (a i / cumWeight a (k + 1)) • (x i - xstar) := by
          rw [← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun i _ => (smul_sub _ _ _).symm
      _ = (1 / (cumWeight a (k + 1) * m)) • z (k + 1) +
            ∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • (x i - xstar) +
            (a (k + 1) / cumWeight a (k + 1)) • (x (k + 1) - xstar) := by
          rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; abel
  have hcoeff1 : cumWeight a k / cumWeight a (k + 1) + a (k + 1) / cumWeight a (k + 1) = 1 := by
    rw [← add_div, ← hAk_eq, div_self hAk1.ne']
  set A := (cumWeight a k / cumWeight a (k + 1)) • (y (k + 1) - xstar)
  set B := (a (k + 1) / cumWeight a (k + 1)) • ((1 / (cumWeight a (k + 1) * m)) • z (k + 1))
  set C := (a (k + 1) / cumWeight a (k + 1)) •
    ∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • (x i - xstar)
  have hΔ_eq : (1 - (a (k + 1) / cumWeight a (k + 1)) ^ 2) • (x (k + 1) - xstar) = A + B + C := by
    have hsub : x (k + 1) - xstar =
        (cumWeight a k / cumWeight a (k + 1)) • (y (k + 1) - xstar) +
          (a (k + 1) / cumWeight a (k + 1)) •
            ((1 / (cumWeight a (k + 1) * m)) •
              (z (k + 1) + m • ∑ i ∈ Finset.Icc 1 (k + 1), a i • x i) - xstar) := by
      have hxs : xstar = (cumWeight a k / cumWeight a (k + 1)) • xstar +
          (a (k + 1) / cumWeight a (k + 1)) • xstar := by
        rw [← add_smul, hcoeff1, one_smul]
      rw [smul_sub, smul_sub]
      calc x (k + 1) - xstar
          = ((cumWeight a k / cumWeight a (k + 1)) • y (k + 1) +
              (a (k + 1) / cumWeight a (k + 1)) •
                ((1 / (cumWeight a (k + 1) * m)) •
                  (z (k + 1) + m • ∑ i ∈ Finset.Icc 1 (k + 1), a i • x i))) -
            ((cumWeight a k / cumWeight a (k + 1)) • xstar +
              (a (k + 1) / cumWeight a (k + 1)) • xstar) := by rw [← h46a, ← hxs]
        _ = _ := by abel
    rw [hu_shift, smul_add, smul_add,
      smul_smul (a (k + 1) / cumWeight a (k + 1)) (a (k + 1) / cumWeight a (k + 1)), ← sq] at hsub
    have hsub' : x (k + 1) - xstar =
        A + B + C + (a (k + 1) / cumWeight a (k + 1)) ^ 2 • (x (k + 1) - xstar) :=
      hsub.trans (by dsimp only [A, B, C]; abel)
    rw [sub_smul, one_smul]
    calc (x (k + 1) - xstar) - (a (k + 1) / cumWeight a (k + 1)) ^ 2 • (x (k + 1) - xstar)
        = (A + B + C + (a (k + 1) / cumWeight a (k + 1)) ^ 2 • (x (k + 1) - xstar)) -
            (a (k + 1) / cumWeight a (k + 1)) ^ 2 • (x (k + 1) - xstar) :=
          congrArg (· - (a (k + 1) / cumWeight a (k + 1)) ^ 2 • (x (k + 1) - xstar)) hsub'
      _ = A + B + C := add_sub_cancel_right _ _
  have hc_ge : (3 / 4 : ℝ) ≤ 1 - (a (k + 1) / cumWeight a (k + 1)) ^ 2 := by nlinarith only [hr_nn, hrat_le]
  have hnorm_Δ : ‖x (k + 1) - xstar‖ ^ 2 ≤ 2 * ‖A + B + C‖ ^ 2 := by
    have hn := congrArg (fun v => ‖v‖ ^ 2) hΔ_eq
    rw [norm_smul, Real.norm_of_nonneg (by linarith only [hc_ge]), mul_pow] at hn
    have hsq : (9 / 16 : ℝ) ≤ (1 - (a (k + 1) / cumWeight a (k + 1)) ^ 2) ^ 2 := by nlinarith only [hc_ge]
    nlinarith only [hn, hsq, sq_nonneg ‖x (k + 1) - xstar‖]
  have hABC := norm_sq_add3_le A B C
  have hA_bnd : ‖A‖ ^ 2 ≤ 2 * ‖x k - xstar‖ ^ 2 + 2 * η k ^ 2 * ‖g k‖ ^ 2 := by
    have hyk : y (k + 1) - xstar = (x k - xstar) - η k • g k := by rw [(hrun k hk).2.2]; abel
    dsimp only [A]
    rw [norm_smul, Real.norm_of_nonneg hrho_nn, mul_pow, hyk]
    have htri : ‖(x k - xstar) - η k • g k‖ ≤ ‖x k - xstar‖ + |η k| * ‖g k‖ := by
      calc ‖(x k - xstar) - η k • g k‖
          ≤ ‖x k - xstar‖ + ‖η k • g k‖ := norm_sub_le _ _
        _ = ‖x k - xstar‖ + |η k| * ‖g k‖ := by rw [norm_smul, Real.norm_eq_abs]
    have hsq : ‖(x k - xstar) - η k • g k‖ ^ 2 ≤ 2 * ‖x k - xstar‖ ^ 2 + 2 * η k ^ 2 * ‖g k‖ ^ 2 := by
      have h1 : ‖(x k - xstar) - η k • g k‖ ^ 2 ≤ (‖x k - xstar‖ + |η k| * ‖g k‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 : (|η k| * ‖g k‖) ^ 2 = η k ^ 2 * ‖g k‖ ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith [sq_nonneg (‖x k - xstar‖ - |η k| * ‖g k‖)]
    have hrho_sq : (cumWeight a k / cumWeight a (k + 1)) ^ 2 ≤ 1 := by nlinarith only [hrho_nn, hrho_le]
    calc (cumWeight a k / cumWeight a (k + 1)) ^ 2 * ‖(x k - xstar) - η k • g k‖ ^ 2
        ≤ 1 * ‖(x k - xstar) - η k • g k‖ ^ 2 := mul_le_mul_of_nonneg_right hrho_sq (sq_nonneg _)
      _ = ‖(x k - xstar) - η k • g k‖ ^ 2 := one_mul _
      _ ≤ 2 * ‖x k - xstar‖ ^ 2 + 2 * η k ^ 2 * ‖g k‖ ^ 2 := hsq
  have hsum_sub_le : ∑ i ∈ Finset.Icc 1 k, a i / cumWeight a (k + 1) ≤ 1 := by
    rw [← Finset.sum_div]; exact hrho_le
  have hr_sq : (a (k + 1) / cumWeight a (k + 1)) ^ 2 ≤ 1 := by nlinarith only [hr_nn, hrat_le]
  have hB_bnd : ‖B‖ ^ 2 ≤ (1 / m ^ 2) * ∑ i ∈ Finset.Icc 1 k, ‖g i‖ ^ 2 := by
    have hz : z (k + 1) = -(∑ i ∈ Finset.Icc 1 k, a i • g i) := z_eq_neg_sum hm ha hrun k
    have hB_eq : (1 / (cumWeight a (k + 1) * m)) • z (k + 1) =
        -(1 / m) • ∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • g i := by
      rw [hz, smul_neg, neg_smul, Finset.smul_sum, Finset.smul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul]; congr 1; field_simp [hAk1.ne', hm.ne']
    dsimp only [B]
    rw [hB_eq, norm_smul, Real.norm_of_nonneg hr_nn, mul_pow,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / m), mul_pow]
    have hws := norm_sq_weighted_sum_le (Finset.Icc 1 k) (fun i => a i / cumWeight a (k + 1)) g
      (fun i hi => div_nonneg (ha i (Finset.mem_Icc.mp hi).1).le hAk1.le) hsum_sub_le
    have h1m : (1 / m) ^ 2 = 1 / m ^ 2 := by ring
    rw [h1m]
    calc (a (k + 1) / cumWeight a (k + 1)) ^ 2 *
          ((1 / m ^ 2) * ‖∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • g i‖ ^ 2)
        ≤ 1 * ((1 / m ^ 2) * ‖∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • g i‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hr_sq (by positivity)
      _ = (1 / m ^ 2) * ‖∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • g i‖ ^ 2 := one_mul _
      _ ≤ (1 / m ^ 2) * ∑ i ∈ Finset.Icc 1 k, ‖g i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hws (by positivity)
  have hC_bnd : ‖C‖ ^ 2 ≤ ∑ i ∈ Finset.Icc 1 k, ‖x i - xstar‖ ^ 2 := by
    dsimp only [C]
    rw [norm_smul, Real.norm_of_nonneg hr_nn, mul_pow]
    have hws := norm_sq_weighted_sum_le (Finset.Icc 1 k) (fun i => a i / cumWeight a (k + 1))
      (fun i => x i - xstar)
      (fun i hi => div_nonneg (ha i (Finset.mem_Icc.mp hi).1).le hAk1.le) hsum_sub_le
    calc (a (k + 1) / cumWeight a (k + 1)) ^ 2 *
          ‖∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • (x i - xstar)‖ ^ 2
        ≤ 1 * ‖∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • (x i - xstar)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hr_sq (sq_nonneg _)
      _ = ‖∑ i ∈ Finset.Icc 1 k, (a i / cumWeight a (k + 1)) • (x i - xstar)‖ ^ 2 := one_mul _
      _ ≤ ∑ i ∈ Finset.Icc 1 k, ‖x i - xstar‖ ^ 2 := hws
  have h6 : 6 * (1 / m ^ 2 * ∑ i ∈ Finset.Icc 1 k, ‖g i‖ ^ 2) =
      6 / m ^ 2 * ∑ i ∈ Finset.Icc 1 k, ‖g i‖ ^ 2 := by ring
  linarith only [hnorm_Δ, hABC, hA_bnd, hB_bnd, hC_bnd, h6]

private noncomputable def MSum (m L δ α : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (1 / m ^ 2, 1 / m ^ 2)
  | k + 1 =>
      let prev := MSum m L δ α k
      let rk := scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α k
      let Mk1 := 12 * prev.1 + 12 * rk ^ 2 * (2 * (1 + δ) * L ^ 2 * prev.1 + 2) +
        (6 / m ^ 2) * (2 * (1 + δ) * L ^ 2 * prev.2 + 2 * (k : ℝ)) + 6 * prev.2
      (Mk1, prev.2 + Mk1)

private noncomputable def Mseq (m L δ α : ℝ) (k : ℕ) : ℝ := (MSum m L δ α k).1

private lemma MSum_snd_eq (m L δ α : ℝ) (k : ℕ) :
    (MSum m L δ α k).2 = ∑ i ∈ Finset.Icc 1 k, Mseq m L δ α i := by
  induction k with
  | zero => simp [MSum]
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
    · simp [MSum, Mseq]
    · have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← ih]
      cases j with
      | zero => omega
      | succ j' => simp only [MSum, Mseq]; ring

private noncomputable def Eseq (m L δ α : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 =>
      let r1 := scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α 1
      (1 + δ) * L * r1 ^ 2 / 2 + (1 + δ) / (2 * m)
  | k + 1 =>
      let rk := scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α (k + 1)
      Eseq m L δ α k + (1 + δ) * L * rk ^ 2 * (L ^ 2 * Mseq m L δ α (k + 1)) + L * rk ^ 2

theorem moment_bounds_schedule_impl :
    ∀ m L δ α : ℝ, 0 < m → m ≤ L → 0 ≤ δ → 0 < α →
    ∃ B : ℕ → ℝ, ∀ (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ →
      ∀ (𝒢 : Filtration ℕ mΩ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (sig2 : ℝ) (a η : ℕ → ℝ)
        (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xstar : EuclideanSpace ℝ (Fin d)),
      TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g → IsMinOn f Set.univ xstar →
      ∀ k : ℕ, 1 ≤ k →
        ∫ ω, ‖x k ω - xstar‖ ^ 2 ∂μ ≤
          B k * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) + sig2) ∧
        ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ ≤
          B k * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) + sig2) ∧
        ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
          B k * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) + sig2) := by
  intro m L δ α hm hmL hδ hα
  have hL : 0 < L := hm.trans_le hmL
  refine ⟨fun k => max (Mseq m L δ α k) (max (L ^ 2 * Mseq m L δ α k) (Eseq m L δ α k)), ?_⟩
  intro d Ω mΩ μ _ 𝒢 f sig2 a η x y z g xstar hset hxstar
  obtain ⟨hf, _, hsig, _, ha, hrun, hgrowth, hx1, hx1int, hη_eq, hratio⟩ := hset
  set D0 : ℝ := ∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ
  have hD0_nn : 0 ≤ D0 := integral_nonneg fun ω => sq_nonneg _
  have hD0s_nn : 0 ≤ D0 + sig2 := add_nonneg hD0_nn hsig
  have hmom := fun k hk => moment_integrability hm hmL hδ hsig hf a η ha x y z g hrun hgrowth
    hx1 hx1int xstar k hk
  have hΔ_int : ∀ k, 1 ≤ k → Integrable (fun ω => ‖x k ω - xstar‖ ^ 2) μ := fun k hk => by
    have hxm : AEStronglyMeasurable (x k) μ := ((hmom k hk).1.mono (𝒢.le k)).aestronglyMeasurable
    have hxi := (hmom k hk).2.1
    refine ((hxi.const_mul 2).add (integrable_const (2 * ‖xstar‖ ^ 2))).mono'
      ((hxm.sub aestronglyMeasurable_const).norm.pow 2) (ae_of_all _ fun ω => ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
    have htr : ‖x k ω - xstar‖ ≤ ‖x k ω‖ + ‖xstar‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (x k ω), norm_nonneg xstar, norm_nonneg (x k ω - xstar),
      sq_nonneg (‖x k ω‖ - ‖xstar‖)]
  have hgrad_le_Δ : ∀ k, 1 ≤ k →
      ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ ≤ L ^ 2 * ∫ ω, ‖x k ω - xstar‖ ^ 2 ∂μ := fun k hk => by
    have h := integral_mono (hmom k hk).2.2.2.2.2.2.2.2 ((hΔ_int k hk).const_mul (L ^ 2))
      (fun ω => classF_grad_sq_le_L_sq hm hmL hf hxstar (x k ω))
    rwa [integral_const_mul] at h
  have hg_le_grad : ∀ k, 1 ≤ k →
      ∫ ω, ‖g k ω‖ ^ 2 ∂μ ≤ 2 * (1 + δ) * (∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ) + 2 * sig2 := fun k hk => by
    have hgr_int := (hmom k hk).2.2.2.2.2.2.2.2
    have hε_int := (hgrowth k hk).2.1
    have hpt : ∀ ω, ‖g k ω‖ ^ 2 ≤ 2 * ‖g k ω - gradient f (x k ω)‖ ^ 2 + 2 * ‖gradient f (x k ω)‖ ^ 2 := by
      intro ω
      have htr : ‖g k ω‖ ≤ ‖g k ω - gradient f (x k ω)‖ + ‖gradient f (x k ω)‖ :=
        norm_le_norm_sub_add _ _
      nlinarith [norm_nonneg (g k ω), norm_nonneg (g k ω - gradient f (x k ω)),
        norm_nonneg (gradient f (x k ω)),
        sq_nonneg (‖g k ω - gradient f (x k ω)‖ - ‖gradient f (x k ω)‖)]
    have hsum_int : Integrable (fun ω => 2 * ‖g k ω - gradient f (x k ω)‖ ^ 2 +
        2 * ‖gradient f (x k ω)‖ ^ 2) μ := (hε_int.const_mul 2).add (hgr_int.const_mul 2)
    have hint := integral_mono (hmom k hk).2.2.1 hsum_int hpt
    rw [integral_add (hε_int.const_mul 2) (hgr_int.const_mul 2), integral_const_mul,
      integral_const_mul] at hint
    have hε_bnd : ∫ ω, ‖g k ω - gradient f (x k ω)‖ ^ 2 ∂μ ≤
        δ * (∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ) + sig2 := by
      have h1 : ∫ ω, ‖g k ω - gradient f (x k ω)‖ ^ 2 ∂μ =
          ∫ ω, μ[fun ω => ‖g k ω - gradient f (x k ω)‖ ^ 2 | 𝒢 k] ω ∂μ :=
        (integral_condExp (𝒢.le k)).symm
      have h2 : ∫ ω, μ[fun ω => ‖g k ω - gradient f (x k ω)‖ ^ 2 | 𝒢 k] ω ∂μ ≤
          ∫ ω, (δ * ‖gradient f (x k ω)‖ ^ 2 + sig2) ∂μ :=
        integral_mono_ae integrable_condExp ((hgr_int.const_mul δ).add (integrable_const sig2))
          (hgrowth k hk).2.2.2
      rw [integral_add (hgr_int.const_mul δ) (integrable_const sig2), integral_const_mul,
        integral_const, probReal_univ, one_smul] at h2
      linarith
    linarith
  have hM_bound : ∀ n : ℕ, 1 ≤ n →
      ∀ i ∈ Finset.Icc 1 n, ∫ ω, ‖x i ω - xstar‖ ^ 2 ∂μ ≤ Mseq m L δ α i * (D0 + sig2) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · intro i hi
        have hi1 : i = 1 := by simp only [Finset.mem_Icc] at hi; omega
        subst hi1
        have h1 := integral_mono (hΔ_int 1 le_rfl)
          ((hmom 1 le_rfl).2.2.2.2.2.2.2.2.const_mul (1 / m ^ 2))
          (fun ω => classF_dist_sq_le_grad_sq hm hmL hf hxstar (x 1 ω))
        rw [integral_const_mul] at h1
        have hM1 : Mseq m L δ α 1 = 1 / m ^ 2 := rfl
        rw [hM1]
        have : 0 ≤ 1 / m ^ 2 := by positivity
        nlinarith [h1, hsig]
      · have ihk := ih hk_pos
        intro i hi
        have hi_le : i ≤ k + 1 := (Finset.mem_Icc.mp hi).2
        have hi_ge : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        rcases eq_or_lt_of_le hi_le with rfl | hlt
        · have hrat_le : a (k + 1) / cumWeight a (k + 1) ≤ 1 / 2 := by
            rw [hratio (k + 1) (by omega), hη_eq (k + 1) (by omega)]
            exact sqrt_mul_scheduleR_le_half hm hmL hδ (k + 1) (by omega)
          have hpt : ∀ ω, ‖x (k + 1) ω - xstar‖ ^ 2 ≤
              12 * ‖x k ω - xstar‖ ^ 2 + 12 * η k ^ 2 * ‖g k ω‖ ^ 2 +
                (6 / m ^ 2) * ∑ j ∈ Finset.Icc 1 k, ‖g j ω‖ ^ 2 +
                6 * ∑ j ∈ Finset.Icc 1 k, ‖x j ω - xstar‖ ^ 2 := fun ω =>
            delta_succ_bound hm ha (hrun ω) xstar k hk_pos hrat_le
          have hI1 : Integrable (fun ω => 12 * ‖x k ω - xstar‖ ^ 2) μ := (hΔ_int k hk_pos).const_mul 12
          have hI2 : Integrable (fun ω => 12 * η k ^ 2 * ‖g k ω‖ ^ 2) μ :=
            (hmom k hk_pos).2.2.1.const_mul (12 * η k ^ 2)
          have hI3 : Integrable (fun ω => (6 / m ^ 2) * ∑ j ∈ Finset.Icc 1 k, ‖g j ω‖ ^ 2) μ :=
            (integrable_finsetSum _ fun j hj => (hmom j (Finset.mem_Icc.mp hj).1).2.2.1).const_mul _
          have hI4 : Integrable (fun ω => 6 * ∑ j ∈ Finset.Icc 1 k, ‖x j ω - xstar‖ ^ 2) μ :=
            (integrable_finsetSum _ fun j hj => hΔ_int j (Finset.mem_Icc.mp hj).1).const_mul _
          have hI12 : Integrable (fun ω => 12 * ‖x k ω - xstar‖ ^ 2 + 12 * η k ^ 2 * ‖g k ω‖ ^ 2) μ :=
            hI1.add hI2
          have hI123 : Integrable (fun ω => 12 * ‖x k ω - xstar‖ ^ 2 + 12 * η k ^ 2 * ‖g k ω‖ ^ 2 +
              (6 / m ^ 2) * ∑ j ∈ Finset.Icc 1 k, ‖g j ω‖ ^ 2) μ := hI12.add hI3
          have hI1234 : Integrable (fun ω => 12 * ‖x k ω - xstar‖ ^ 2 + 12 * η k ^ 2 * ‖g k ω‖ ^ 2 +
              (6 / m ^ 2) * ∑ j ∈ Finset.Icc 1 k, ‖g j ω‖ ^ 2 +
              6 * ∑ j ∈ Finset.Icc 1 k, ‖x j ω - xstar‖ ^ 2) μ := hI123.add hI4
          have hint := integral_mono (hΔ_int (k + 1) hk1) hI1234 hpt
          rw [integral_add hI123 hI4, integral_add hI12 hI3,
            integral_add hI1 hI2, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul,
            integral_finsetSum _ fun j hj => (hmom j (Finset.mem_Icc.mp hj).1).2.2.1,
            integral_finsetSum _ fun j hj => hΔ_int j (Finset.mem_Icc.mp hj).1] at hint
          have hg_bnd_all : ∀ j ∈ Finset.Icc 1 k,
              ∫ ω, ‖g j ω‖ ^ 2 ∂μ ≤ (2 * (1 + δ) * L ^ 2 * Mseq m L δ α j + 2) * (D0 + sig2) := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have h1 := hg_le_grad j hj1
            have h2 := hgrad_le_Δ j hj1
            have h3 := ihk j hj
            have h4 : 2 * (1 + δ) * ∫ ω, ‖gradient f (x j ω)‖ ^ 2 ∂μ ≤
                2 * (1 + δ) * (L ^ 2 * (Mseq m L δ α j * (D0 + sig2))) :=
              mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg L))) (by positivity)
            nlinarith [hD0_nn]
          have hsum_g : ∑ j ∈ Finset.Icc 1 k, ∫ ω, ‖g j ω‖ ^ 2 ∂μ ≤
              (2 * (1 + δ) * L ^ 2 * (MSum m L δ α k).2 + 2 * (k : ℝ)) * (D0 + sig2) := by
            have h1 : ∑ j ∈ Finset.Icc 1 k, (2 * (1 + δ) * L ^ 2 * Mseq m L δ α j + 2) =
                2 * (1 + δ) * L ^ 2 * (MSum m L δ α k).2 + 2 * (k : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← MSum_snd_eq, Finset.sum_const,
                Nat.card_Icc, nsmul_eq_mul]
              have : (k + 1 - 1 : ℕ) = k := by omega
              rw [this]; ring
            rw [← h1, Finset.sum_mul]
            exact Finset.sum_le_sum hg_bnd_all
          have hsum_Δ : ∑ j ∈ Finset.Icc 1 k, ∫ ω, ‖x j ω - xstar‖ ^ 2 ∂μ ≤
              (MSum m L δ α k).2 * (D0 + sig2) := by
            rw [MSum_snd_eq, Finset.sum_mul]; exact Finset.sum_le_sum ihk
          have hgk := hg_bnd_all k (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩)
          have hΔk := ihk k (Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩)
          have hM_unfold : Mseq m L δ α (k + 1) =
              12 * Mseq m L δ α k +
                12 * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α k ^ 2 *
                  (2 * (1 + δ) * L ^ 2 * Mseq m L δ α k + 2) +
                (6 / m ^ 2) * (2 * (1 + δ) * L ^ 2 * (MSum m L δ α k).2 + 2 * (k : ℝ)) +
                6 * (MSum m L δ α k).2 := by
            cases k with
            | zero => omega
            | succ k' => rfl
          rw [hη_eq k hk_pos] at hint
          rw [hM_unfold]
          have hmul1 : 12 * ∫ ω, ‖x k ω - xstar‖ ^ 2 ∂μ ≤ 12 * (Mseq m L δ α k * (D0 + sig2)) := by
            linarith
          have hmul2 : 12 * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α k ^ 2 *
                ∫ ω, ‖g k ω‖ ^ 2 ∂μ ≤
              12 * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α k ^ 2 *
                ((2 * (1 + δ) * L ^ 2 * Mseq m L δ α k + 2) * (D0 + sig2)) :=
            mul_le_mul_of_nonneg_left hgk (by positivity)
          have hmul3 : (6 / m ^ 2) * ∑ j ∈ Finset.Icc 1 k, ∫ ω, ‖g j ω‖ ^ 2 ∂μ ≤
              (6 / m ^ 2) * ((2 * (1 + δ) * L ^ 2 * (MSum m L δ α k).2 + 2 * (k : ℝ)) * (D0 + sig2)) :=
            mul_le_mul_of_nonneg_left hsum_g (by positivity)
          have hmul4 : 6 * ∑ j ∈ Finset.Icc 1 k, ∫ ω, ‖x j ω - xstar‖ ^ 2 ∂μ ≤
              6 * ((MSum m L δ α k).2 * (D0 + sig2)) :=
            mul_le_mul_of_nonneg_left hsum_Δ (by positivity)
          linarith only [hint, hmul1, hmul2, hmul3, hmul4]
        · exact ihk i (Finset.mem_Icc.mpr ⟨hi_ge, by omega⟩)
  have hE_bound : ∀ k : ℕ, 1 ≤ k →
      ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
        Eseq m L δ α k * (D0 + sig2) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ j ih =>
      intro hj1
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
      · have h41 := theorem_4_1 hm hmL hδ hsig hf a η ha x y z g hrun hgrowth hx1 hx1int hxstar 1 le_rfl
        have hA0 : cumWeight a 0 = 0 := by unfold cumWeight; simp
        have hA1 : cumWeight a 1 = a 1 := by unfold cumWeight; simp
        have ha1 : 0 < a 1 := ha 1 le_rfl
        rw [Nat.sub_self, hA0, zero_div, zero_mul, hA1, hη_eq 1 le_rfl] at h41
        have hr1_pos : 0 < scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α 1 :=
          scheduleR_pos hm hmL hδ 1 le_rfl
        have ha1_sq : a 1 ^ 2 / (2 * a 1 ^ 2 * m) = 1 / (2 * m) := by
          field_simp [ha1.ne', hm.ne']
        have hda1_sq : (1 + δ) * a 1 ^ 2 / (2 * a 1 ^ 2 * m) = (1 + δ) / (2 * m) := by
          field_simp [ha1.ne', hm.ne']
        rw [ha1_sq, hda1_sq] at h41
        change ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar 2 ∂μ ≤
          ((1 + δ) * L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α 1 ^ 2 / 2 +
            (1 + δ) / (2 * m)) * (D0 + sig2)
        have hr_sig : (L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α 1 ^ 2 / 2 + 1 / (2 * m)) * sig2 ≤
            ((1 + δ) * L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α 1 ^ 2 / 2 +
              (1 + δ) / (2 * m)) * sig2 := by
          have h1 : L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α 1 ^ 2 / 2 + 1 / (2 * m) ≤
              (1 + δ) * L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α 1 ^ 2 / 2 +
                (1 + δ) / (2 * m) := by
            have hLsq : 0 ≤ L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α 1 ^ 2 / 2 := by positivity
            have hm1 : 0 ≤ 1 / (2 * m) := by positivity
            have h12 : (1 + δ) / (2 * m) = (1 + δ) * (1 / (2 * m)) := by ring
            nlinarith
          exact mul_le_mul_of_nonneg_right h1 hsig
        nlinarith [h41, hr1_pos, hD0_nn, hr_sig]
      · have ihj := ih hj_pos
        have hrec := recursion_theorem_5_1 hm hmL hδ hsig hf a η ha hratio x y z g hrun hgrowth
          hx1 hx1int hxstar (j + 1) (by omega)
        have hV_nn : 0 ≤ ∫ ω, gapV f m a (fun l => x l ω) (fun l => y l ω) (fun l => g l ω) xstar (j + 1) ∂μ :=
          hrec.2.2
        have hη_pos : 0 < η (j + 1) := by
          rw [hη_eq (j + 1) (by omega)]
          exact scheduleR_pos hm hmL hδ (j + 1) (by omega)
        have hcoef_le1 : 1 - Real.sqrt (m * L) * η (j + 1) ≤ 1 := by
          have : 0 ≤ Real.sqrt (m * L) * η (j + 1) := mul_nonneg (Real.sqrt_nonneg _) hη_pos.le
          linarith
        have hgr_nn : 0 ≤ ∫ ω, ‖gradient f (x (j + 1) ω)‖ ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
        have hgr_bnd : ∫ ω, ‖gradient f (x (j + 1) ω)‖ ^ 2 ∂μ ≤
            L ^ 2 * Mseq m L δ α (j + 1) * (D0 + sig2) := by
          have h1 := hgrad_le_Δ (j + 1) (by omega)
          have h2 := hM_bound (j + 1) (by omega) (j + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg L)
          linarith
        have hE_unfold : Eseq m L δ α (j + 1) =
            Eseq m L δ α j +
              (1 + δ) * L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α (j + 1) ^ 2 *
                (L ^ 2 * Mseq m L δ α (j + 1)) +
              L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α (j + 1) ^ 2 := by
          cases j with
          | zero => omega
          | succ j' => rfl
        rw [hE_unfold]
        have h1 := hrec.1
        rw [hη_eq (j + 1) (by omega)] at h1 hη_pos hcoef_le1
        have hterm1 : (1 - Real.sqrt (m * L) * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α (j + 1)) *
              ∫ ω, gapV f m a (fun l => x l ω) (fun l => y l ω) (fun l => g l ω) xstar (j + 1) ∂μ ≤
            Eseq m L δ α j * (D0 + sig2) := by
          calc _ ≤ 1 * ∫ ω, gapV f m a (fun l => x l ω) (fun l => y l ω) (fun l => g l ω) xstar (j + 1) ∂μ :=
                mul_le_mul_of_nonneg_right hcoef_le1 hV_nn
            _ = _ := one_mul _
            _ ≤ Eseq m L δ α j * (D0 + sig2) := ihj
        have hterm2 : (1 + δ) * L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α (j + 1) ^ 2 *
              ∫ ω, ‖gradient f (x (j + 1) ω)‖ ^ 2 ∂μ ≤
            (1 + δ) * L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α (j + 1) ^ 2 *
              (L ^ 2 * Mseq m L δ α (j + 1) * (D0 + sig2)) :=
          mul_le_mul_of_nonneg_left hgr_bnd (by positivity)
        have hterm3 : L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α (j + 1) ^ 2 * sig2 ≤
            L * scheduleR (Real.sqrt (m * L)) (2 * L * (1 + δ)) α (j + 1) ^ 2 * (D0 + sig2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith [h1, hterm1, hterm2, hterm3, hη_pos, hgr_nn]
  intro k hk
  have h1 := hM_bound k hk k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  have h2 : ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ ≤ L ^ 2 * Mseq m L δ α k * (D0 + sig2) := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg L)
    linarith [hgrad_le_Δ k hk]
  have h3 := hE_bound k hk
  refine ⟨h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0s_nn),
    h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hD0s_nn),
    h3.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hD0s_nn)⟩

end AccelSGDGrowthMomBnd

open MeasureTheory AccelSGDGrowth

universe u

theorem solution :
    ∀ m L δ α : ℝ, 0 < m → m ≤ L → 0 ≤ δ → 0 < α →
    ∃ B : ℕ → ℝ, ∀ (d : ℕ) (Ω : Type u) (mΩ : MeasurableSpace Ω) (μ : Measure Ω),
      IsProbabilityMeasure μ →
      ∀ (𝒢 : Filtration ℕ mΩ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (sig2 : ℝ) (a η : ℕ → ℝ)
        (x y z g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (xstar : EuclideanSpace ℝ (Fin d)),
      TailDAMSetting μ 𝒢 f m L δ sig2 α a η x y z g → IsMinOn f Set.univ xstar →
      ∀ k : ℕ, 1 ≤ k →
        ∫ ω, ‖x k ω - xstar‖ ^ 2 ∂μ ≤
          B k * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) + sig2) ∧
        ∫ ω, ‖gradient f (x k ω)‖ ^ 2 ∂μ ≤
          B k * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) + sig2) ∧
        ∫ ω, gapV f m a (fun j => x j ω) (fun j => y j ω) (fun j => g j ω) xstar (k + 1) ∂μ ≤
          B k * ((∫ ω, ‖gradient f (x 1 ω)‖ ^ 2 ∂μ) + sig2) :=
  AccelSGDGrowthMomBnd.moment_bounds_schedule_impl
