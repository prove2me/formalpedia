-- Prove2me | solution 1 for MinimaxAltRegret.Main.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:19:17.339381+00:00
-- url     : https://prove2.me/submissions/fbe55340-b3d9-4cd9-8e08-4b72881a9204

import Theorems.hex_c7.hex_57.Thm_MinimaxAltRegret_Main_proposition_A_2

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace MinimaxAltRegret.Main.AltB32

open MinimaxAltRegret.Main

variable {d : ℕ}

lemma ew_sum (hd : 0 < d) (η : ℝ) (R : ExpertVector d) : ∑ i, expertEW η R i = 1 := by
  have hpos : 0 < ∑ j, Real.exp (η * R j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  simp only [expertEW, ← Finset.sum_div]
  exact div_self hpos.ne'

lemma ew_pos (hd : 0 < d) (η : ℝ) (R : ExpertVector d) (i : Fin d) : 0 < expertEW η R i := by
  have hpos : 0 < ∑ j, Real.exp (η * R j) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  exact div_pos (Real.exp_pos _) hpos

lemma var_nonneg (hd : 0 < d) (η : ℝ) (R v : ExpertVector d) :
    0 ≤ expertVariance (expertEW η R) v := by
  unfold expertVariance expertMean
  exact Finset.sum_nonneg fun i _ => mul_nonneg (ew_pos hd η R i).le (sq_nonneg _)

lemma centered_sum (q v : ExpertVector d) (hq : ∑ i, q i = 1) :
    ∑ i, q i * expertCentered q v i = 0 := by
  simp only [expertCentered, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq, one_mul]
  simp [expertMean]

/-- The left-endpoint derivative identity: the coefficient vector of `-G_2'(0)` is `p`. -/
lemma corr_identity (q z ℓ : ExpertVector d) (hq : ∑ i, q i = 1) (η : ℝ) :
    -expertMean q z + 2*2*η*expertMean q (fun i => expertCentered q z i * expertCentered q ℓ i) +
      2*η^2*expertMean q (fun i => expertCentered q z i * expertCentered q ℓ i ^ 2) =
    -∑ i, q i * (1 - 4*η*expertCentered q ℓ i - 2*η^2*(expertCentered q ℓ i ^ 2 -
        expertVariance q ℓ)) * z i := by
  have hA := centered_sum q ℓ hq
  set a := expertCentered q ℓ with ha
  set c := expertMean q z
  set H := expertVariance q ℓ
  have hH : ∑ i, q i * a i ^ 2 = H := rfl
  have hc : ∑ i, q i * z i = c := rfl
  have e1 : expertMean q (fun i => expertCentered q z i * a i) = ∑ i, q i * a i * z i - c * ∑ i, q i * a i := by
    show ∑ i, q i * ((z i - c) * a i) = _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : expertMean q (fun i => expertCentered q z i * a i ^ 2) = ∑ i, q i * a i^2 * z i - c * ∑ i, q i * a i ^ 2 := by
    show ∑ i, q i * ((z i - c) * a i ^ 2) = _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, q i * (1 - 4*η*a i - 2*η^2*(a i ^ 2 - H)) * z i =
      c - 4*η*∑ i, q i * a i * z i - 2*η^2*∑ i, q i * a i^2 * z i + 2*η^2*H*c := by
    rw [← hc]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, e3, hA, hH]
  ring

lemma mean_mem (hd : 0 < d) (q v : ExpertVector d) (hq : ∑ i, q i = 1) (hq0 : ∀ i, 0 ≤ q i)
    (hv : ∀ i, v i ∈ Set.Icc (-1:ℝ) 1) : expertMean q v ∈ Set.Icc (-1:ℝ) 1 := by
  simp only [expertMean, Set.mem_Icc]
  constructor
  · calc (-1:ℝ) = ∑ i, q i * (-1) := by rw [← Finset.sum_mul, hq]; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).1 (hq0 i)
  · calc ∑ i, q i * v i ≤ ∑ i, q i * 1 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i).2 (hq0 i)
      _ = 1 := by rw [← Finset.sum_mul, hq]; ring

lemma corr_mem (hd : 0 < d) (R ℓ : ExpertVector d) (hℓ : ∀ i, ℓ i ∈ Set.Icc (-1 : ℝ) 1) :
    expertCorrection (1/10) R ℓ ∈ stdSimplex ℝ (Fin d) := by
  set q := expertEW (1/10) R
  have hq := ew_sum hd (1/10) R
  have hq0 : ∀ i, 0 ≤ q i := fun i => (ew_pos hd _ R i).le
  have hm := mean_mem hd q ℓ hq hq0 hℓ
  have hH : 0 ≤ expertVariance q ℓ := var_nonneg hd _ R ℓ
  have hA := centered_sum q ℓ hq
  refine ⟨fun i => ?_, ?_⟩
  · simp only [expertCorrection]
    apply mul_nonneg (hq0 i)
    have h1 := hℓ i
    simp only [Set.mem_Icc, expertCentered] at hm h1 ⊢
    have ha1 : ℓ i - expertMean q ℓ ≤ 2 := by linarith
    have ha2 : -2 ≤ ℓ i - expertMean q ℓ := by linarith
    nlinarith
  · simp only [expertCorrection]
    have : ∑ i, q i * (1 - 4 * (1/10) * expertCentered q ℓ i - 2 * (1/10:ℝ) ^ 2 *
        (expertCentered q ℓ i ^ 2 - expertVariance q ℓ)) =
        ∑ i, q i - 4*(1/10) * ∑ i, q i * expertCentered q ℓ i - 2*(1/10:ℝ)^2 *
          (∑ i, q i * expertCentered q ℓ i ^ 2 - expertVariance q ℓ * ∑ i, q i) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hA, hq]
    have : ∑ i, q i * expertCentered q ℓ i ^ 2 = expertVariance q ℓ := rfl
    rw [this]; ring

theorem l32 (d : ℕ) (hd : 0 < d) (R ℓ z : ExpertVector d)
    (hℓ : ∀ i, ℓ i ∈ Set.Icc (-1 : ℝ) 1)
    (hend : ∀ i, ℓ i - z i ∈ Set.Icc (-1 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (expertG 2 (1/10) R ℓ z) ∧
    HasDerivAt (expertG 2 (1/10) R ℓ z)
      (-expertDot (expertCorrection (1/10) R ℓ) z) 0 ∧
    expertCorrection (1/10) R ℓ ∈ stdSimplex ℝ (Fin d) ∧
    Measurable (fun state : ExpertVector d × ExpertVector d =>
      expertCorrection (1/10) state.1 state.2) := by
  have hA2 := proposition_A_2 d hd 2 (1/10) (by norm_num) (by norm_num) R ℓ z hℓ hend
  refine ⟨?_, ?_, corr_mem hd R ℓ hℓ, ?_⟩
  · apply concaveOn_of_deriv2_nonpos' (convex_Icc 0 1)
    · exact fun θ hθ => (hA2 θ hθ).1.differentiableAt.differentiableWithinAt
    · exact fun θ hθ => (hA2 θ hθ).2.1.differentiableAt.differentiableWithinAt
    · intro θ hθ
      show deriv (deriv (expertG 2 (1/10) R ℓ z)) θ ≤ 0
      have h := (hA2 θ hθ).2.2
      have hv := var_nonneg hd (1/10) (fun i => R i - θ * z i) z
      refine h.trans ?_
      nlinarith
  · have h0 := (hA2 0 ⟨le_refl _, zero_le_one⟩).1
    have hR : (fun i => R i - 0 * z i) = R := by funext i; simp
    have hL : (fun i => ℓ i - 0 * z i) = ℓ := by funext i; simp
    simp only [hR, hL] at h0
    refine h0.congr_deriv ?_
    rw [corr_identity _ _ _ (ew_sum hd _ R)]
    simp only [expertDot, expertCorrection]
  · apply measurable_pi_lambda
    intro i
    simp only [expertCorrection, expertCentered, expertVariance, expertMean, expertEW]
    fun_prop

end MinimaxAltRegret.Main.AltB32

open MinimaxAltRegret.Main in
theorem solution (d : ℕ) (hd : 0 < d) (R ℓ z : ExpertVector d)
    (hℓ : ∀ i, ℓ i ∈ Set.Icc (-1 : ℝ) 1)
    (hend : ∀ i, ℓ i - z i ∈ Set.Icc (-1 : ℝ) 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (expertG 2 (1/10) R ℓ z) ∧
    HasDerivAt (expertG 2 (1/10) R ℓ z)
      (-expertDot (expertCorrection (1/10) R ℓ) z) 0 ∧
    expertCorrection (1/10) R ℓ ∈ stdSimplex ℝ (Fin d) ∧
    Measurable (fun state : ExpertVector d × ExpertVector d =>
      expertCorrection (1/10) state.1 state.2) :=
  MinimaxAltRegret.Main.AltB32.l32 d hd R ℓ z hℓ hend
