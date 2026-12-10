-- Prove2me | solution 1 for AccelSGDGrowth.eq_4_14
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T08:31:52.524572+00:00
-- url     : https://prove2.me/submissions/0bfc4d05-daeb-40e7-a098-58e3d1247c57

import Mathlib
import Definitions.hex_2f.hex_47.Def_AccelSGDGrowth_IsDAMPlusRun
import Theorems.hex_70.hex_ca.Thm_AccelSGDGrowth_eq_4_7

namespace AccelSGDGrowthEq414

open AccelSGDGrowth

private lemma phi_mono_step {d : ℕ} {m : ℝ} (hm : 0 < m) {a : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {k : ℕ} (hk : 1 ≤ k) (hak : 0 < a k)
    (u : EuclideanSpace ℝ (Fin d)) :
    phi m a x (k - 1) u ≤ phi m a x k u := by
  unfold phi
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have hnn : 0 ≤ a k * m / 2 * ‖u - x k‖ ^ 2 := by positivity
  linarith

private lemma phiStar_quad_diff {d : ℕ} {m : ℝ} (hm : 0 < m) (a : ℕ → ℝ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : 1 ≤ k)
    (ha : ∀ i ∈ Finset.Icc 1 k, 0 < a i) (z w : EuclideanSpace ℝ (Fin d)) :
    phiStar m a x k w - phiStar m a x k z - inner ℝ (w - z) (gradient (phiStar m a x k) z) =
      1 / (2 * (cumWeight a k * m)) * ‖w - z‖ ^ 2 := by
  have hAk : 0 < cumWeight a k := by
    unfold cumWeight
    exact Finset.sum_pos ha ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hk⟩⟩
  have hAm : 0 < cumWeight a k * m := mul_pos hAk hm
  let uz : EuclideanSpace ℝ (Fin d) :=
    (1 / (cumWeight a k * m)) • (z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i)
  let uw : EuclideanSpace ℝ (Fin d) :=
    (1 / (cumWeight a k * m)) • (w + m • ∑ i ∈ Finset.Icc 1 k, a i • x i)
  obtain ⟨_, _, hz_val, hz_grad, _⟩ := (eq_4_7 hm a x k hk ha).1 z uz rfl
  obtain ⟨_, _, hw_val, _, _⟩ := (eq_4_7 hm a x k hk ha).1 w uw rfl
  have hsum : ∑ i ∈ Finset.Icc 1 k, (a i * m) • (uz - x i) = z := by
    have h1 : ∑ i ∈ Finset.Icc 1 k, (a i * m) • (uz - x i) =
        (cumWeight a k * m) • uz - m • ∑ i ∈ Finset.Icc 1 k, a i • x i := by
      unfold cumWeight
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_mul,
        Finset.smul_sum, mul_smul]
      congr 1; refine Finset.sum_congr rfl fun i _ => smul_comm _ _ _
    have huz' : (cumWeight a k * m) • uz = z + m • ∑ i ∈ Finset.Icc 1 k, a i • x i := by
      dsimp only [uz]; rw [smul_smul, mul_one_div_cancel hAm.ne', one_smul]
    rw [h1, huz', add_sub_cancel_right]
  have hphi_diff : phi m a x k uw - phi m a x k uz =
      cumWeight a k * m / 2 * ‖uw - uz‖ ^ 2 + inner ℝ z (uw - uz) := by
    unfold phi
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ i ∈ Finset.Icc 1 k,
        a i * m / 2 * ‖uw - x i‖ ^ 2 - a i * m / 2 * ‖uz - x i‖ ^ 2 =
        a i * m / 2 * ‖uw - uz‖ ^ 2 + inner ℝ ((a i * m) • (uz - x i)) (uw - uz) := fun i _ => by
      have hs : uw - x i = (uw - uz) + (uz - x i) := by abel
      rw [hs, norm_add_sq_real, real_inner_smul_left, real_inner_comm (uz - x i) (uw - uz)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← sum_inner, hsum]
    have hcoeff : ∑ i ∈ Finset.Icc 1 k, a i * m / 2 = cumWeight a k * m / 2 := by
      unfold cumWeight; rw [← Finset.sum_div, ← Finset.sum_mul]
    rw [hcoeff]
  have hdiff_u : uw - uz = (1 / (cumWeight a k * m)) • (w - z) := by
    dsimp only [uw, uz]; rw [← smul_sub]; congr 1; abel
  have hnorm_u : ‖uw - uz‖ ^ 2 = (1 / (cumWeight a k * m)) ^ 2 * ‖w - z‖ ^ 2 := by
    rw [hdiff_u, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have h1 : inner ℝ w uw - inner ℝ z uz - inner ℝ (w - z) uz =
      inner ℝ z (uw - uz) + inner ℝ (w - z) (uw - uz) := by
    rw [inner_sub_right, inner_sub_right, inner_sub_left, inner_sub_left]; ring
  have h2 : inner ℝ (w - z) (uw - uz) = (1 / (cumWeight a k * m)) * ‖w - z‖ ^ 2 := by
    rw [hdiff_u, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hw_val, hz_val, hz_grad]
  have h3 : (inner ℝ w uw - phi m a x k uw) - (inner ℝ z uz - phi m a x k uz) -
      inner ℝ (w - z) uz =
      (inner ℝ w uw - inner ℝ z uz - inner ℝ (w - z) uz) - (phi m a x k uw - phi m a x k uz) := by ring
  rw [h3, h1, h2, hphi_diff, hnorm_u]
  field_simp [hAm.ne']; ring

theorem eq_4_14_impl {d : ℕ} {m : ℝ} (hm : 0 < m) (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → EuclideanSpace ℝ (Fin d)) (hrun : IsDAMPlusRun m a η x y z g)
    (k : ℕ) (hk : 1 ≤ k) :
    (2 ≤ k → ∀ w : EuclideanSpace ℝ (Fin d), phiStar m a x k w ≤ phiStar m a x (k - 1) w) ∧
    phiStar m a x k (z (k + 1)) - phiStar m a x (k - 1) (z k) -
        inner ℝ (z (k + 1) - z k) (gradient (phiStar m a x k) (z k)) ≤
      a k ^ 2 / (2 * (cumWeight a k * m)) * ‖g k‖ ^ 2 := by
  have hak_all : ∀ j, 1 ≤ j → ∀ i ∈ Finset.Icc 1 j, 0 < a i := fun j _ i hi =>
    ha i (Finset.mem_Icc.mp hi).1
  have h413 : 2 ≤ k → ∀ w : EuclideanSpace ℝ (Fin d), phiStar m a x k w ≤ phiStar m a x (k - 1) w := by
    intro hk2 w
    let uk : EuclideanSpace ℝ (Fin d) :=
      (1 / (cumWeight a k * m)) • (w + m • ∑ i ∈ Finset.Icc 1 k, a i • x i)
    let uk1 : EuclideanSpace ℝ (Fin d) :=
      (1 / (cumWeight a (k - 1) * m)) • (w + m • ∑ i ∈ Finset.Icc 1 (k - 1), a i • x i)
    obtain ⟨_, _, hvk, _, _⟩ := (eq_4_7 hm a x k hk (hak_all k hk)).1 w uk rfl
    obtain ⟨hmax1, _, hvk1, _, _⟩ := (eq_4_7 hm a x (k - 1) (by omega) (hak_all (k - 1) (by omega))).1 w uk1 rfl
    rw [hvk, hvk1]
    have hphi := phi_mono_step (x := x) hm hk (ha k hk) uk
    linarith [hmax1 uk]
  refine ⟨h413, ?_⟩
  have hle_zk : phiStar m a x k (z k) ≤ phiStar m a x (k - 1) (z k) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hz1 : z 1 = 0 :=
        ((eq_4_7 hm a x 1 le_rfl (hak_all 1 le_rfl)).2.2 rfl (y 1) (z 1)).mp (hrun 1 le_rfl).1
      rw [hz1]
      have h0 : phiStar m a x 0 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
        unfold phiStar phi; simp
      have h1 : phiStar m a x 1 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
        let u1 := (1 / (cumWeight a 1 * m)) • ((0 : EuclideanSpace ℝ (Fin d)) +
          m • ∑ i ∈ Finset.Icc 1 1, a i • x i)
        obtain ⟨_, _, hv1, _, _⟩ := (eq_4_7 hm a x 1 le_rfl (hak_all 1 le_rfl)).1 0 u1 rfl
        have hu1_eq : u1 = x 1 := by
          have ha1 : 0 < a 1 := ha 1 le_rfl
          have hA1 : cumWeight a 1 = a 1 := by unfold cumWeight; simp
          dsimp only [u1]
          simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, hA1, smul_smul]
          rw [show 1 / (a 1 * m) * (m * a 1) = 1 by field_simp [ha1.ne', hm.ne'], one_smul]
        rw [hv1, hu1_eq, inner_zero_left]
        unfold phi; simp
      rw [h0, h1]
    · exact h413 hk2 (z k)
  have hquad := phiStar_quad_diff hm a x k hk (hak_all k hk) (z k) (z (k + 1))
  have hdz : z (k + 1) - z k = -(a k • g k) := by
    rw [(hrun k hk).2.1]; abel
  have hnorm_dz : ‖z (k + 1) - z k‖ ^ 2 = a k ^ 2 * ‖g k‖ ^ 2 := by
    rw [hdz, norm_neg, norm_smul, Real.norm_of_nonneg (ha k hk).le, mul_pow]
  rw [hnorm_dz] at hquad
  have hcoeff : 1 / (2 * (cumWeight a k * m)) * (a k ^ 2 * ‖g k‖ ^ 2) =
      a k ^ 2 / (2 * (cumWeight a k * m)) * ‖g k‖ ^ 2 := by ring
  linarith

end AccelSGDGrowthEq414

open AccelSGDGrowth

theorem solution {d : ℕ} {m : ℝ} (hm : 0 < m) (a η : ℕ → ℝ) (ha : ∀ k : ℕ, 1 ≤ k → 0 < a k)
    (x y z g : ℕ → EuclideanSpace ℝ (Fin d)) (hrun : IsDAMPlusRun m a η x y z g)
    (k : ℕ) (hk : 1 ≤ k) :
    (2 ≤ k → ∀ w : EuclideanSpace ℝ (Fin d), phiStar m a x k w ≤ phiStar m a x (k - 1) w) ∧
    phiStar m a x k (z (k + 1)) - phiStar m a x (k - 1) (z k) -
        inner ℝ (z (k + 1) - z k) (gradient (phiStar m a x k) (z k)) ≤
      a k ^ 2 / (2 * (cumWeight a k * m)) * ‖g k‖ ^ 2 :=
  AccelSGDGrowthEq414.eq_4_14_impl hm a η ha x y z g hrun k hk
