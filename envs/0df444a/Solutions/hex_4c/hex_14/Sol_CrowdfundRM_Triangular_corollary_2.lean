-- Prove2me | solution 1 for CrowdfundRM.Triangular.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:56.303286+00:00
-- url     : https://prove2.me/submissions/d6ca9b57-eefb-44fc-bd11-bca24ea5d84e

import Mathlib
import Definitions.hex_94.hex_fe.Def_CrowdfundRM_Triangular_Setting

open CrowdfundRM.Triangular MeasureTheory Set Filter

private lemma ac_exp {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (f x)) a b := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hf.continuousOn)
    Real.contDiff_exp.locallyLipschitz.locallyLipschitzOn
  unfold AbsolutelyContinuousOnInterval at hf ⊢
  apply squeeze_zero' _ _ (by simpa only [mul_zero] using hf.const_mul (K : ℝ))
  · exact Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  · rw [eventually_inf_principal]
    filter_upwards with E hE
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      hK.dist_le_mul _ (mem_image_of_mem f (hE.1 i hi).1) _ (mem_image_of_mem f (hE.1 i hi).2)

private lemma pledge_identity {T : ℝ} (hT : 0 ≤ T) (c : ℝ) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 T) (hg : IntervalIntegrable g volume 0 T) :
    (∫ x in (0:ℝ)..T, f x) +
      c * (∫ x in (0:ℝ)..T, Real.exp (c * ∫ u in x..T, g u) * g x *
        ∫ y in (0:ℝ)..x, f y) =
      ∫ x in (0:ℝ)..T, f x * Real.exp (c * ∫ u in x..T, g u) := by
  let P (x : ℝ) := ∫ y in (0:ℝ)..x, f y
  let E (x : ℝ) := Real.exp (c * ∫ u in x..T, g u)
  have h0 : (0:ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have h1 : T ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨hT, le_rfl⟩
  have hP : AbsolutelyContinuousOnInterval P 0 T :=
    hf.absolutelyContinuousOnInterval_intervalIntegral h0
  have e_eq : E = fun x => Real.exp (-c * ∫ u in T..x, g u) := by
    funext x
    dsimp only [E]
    rw [intervalIntegral.integral_symm x T, neg_mul_neg]
  have hE : AbsolutelyContinuousOnInterval E 0 T := by
    rw [e_eq]
    exact ac_exp ((hg.absolutelyContinuousOnInterval_intervalIntegral h1).const_mul (-c))
  have left : (∫ x in (0:ℝ)..T, E x * deriv P x) = ∫ x in (0:ℝ)..T, f x * E x := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hf.ae_hasDerivAt_integral] with x hx h
    have hp : deriv P x = f x := (hx (uIoc_subset_uIcc h) 0 h0).deriv
    rw [hp, mul_comm]
  have right : (∫ x in (0:ℝ)..T, deriv E x * P x) =
      -c * ∫ x in (0:ℝ)..T, E x * g x * P x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hg.ae_hasDerivAt_integral] with x hx h
    rw [e_eq, ((hx (uIoc_subset_uIcc h) T h1).const_mul (-c)).exp.deriv]
    ring
  have hb := hE.integral_mul_deriv_eq_deriv_mul hP
  rw [left, right, show E T = 1 by simp [E], show P 0 = 0 by simp [P],
    one_mul, mul_zero, sub_zero, neg_mul, sub_neg_eq_add] at hb
  exact hb.symm

private lemma survival_integrable {F : ℝ → ℝ} (hF : Antitone F) {r : ℝ} (hr : 0 ≤ r)
    (p T : ℝ) : IntervalIntegrable (fun x => F (p * Real.exp (r * (T - x)))) volume 0 T := by
  have h : Antitone (fun x => Real.exp (r * (T - x))) := fun _ _ hxy =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy T) hr)
  rcases le_total 0 p with hp | hp
  · apply Monotone.intervalIntegrable
    exact fun _ _ hxy => hF (mul_le_mul_of_nonneg_left (h hxy) hp)
  · apply Antitone.intervalIntegrable
    exact fun _ _ hxy => hF (mul_le_mul_of_nonpos_left (h hxy) hp)

theorem solution (M : Campaign) (hM : M.Standing) (p T : ℝ) (hT : 0 ≤ T) :
    M.ntot p T = M.nCor2 p T := by
  obtain ⟨_, _, hr, _, _, _, hi, hh⟩ := hM
  let f (x : ℝ) := Real.exp (-M.k * x) * M.Fbi (p * Real.exp (M.r * (T - x)))
  let H (y : ℝ) := M.Fbh (p * Real.exp (M.r * y))
  let c := M.Lh * M.q * p
  have hf : IntervalIntegrable f volume 0 T :=
    (survival_integrable hi.1 hr.le p T).continuousOn_mul
      (g := fun x => Real.exp (-M.k * x)) (by fun_prop)
  have hg : IntervalIntegrable (fun x => H (T - x)) volume 0 T :=
    survival_integrable hh.1 hr.le p T
  unfold Campaign.ntot Campaign.npi Campaign.nph Campaign.nCor2
  rw [mul_left_comm (M.Lh * M.q * p) (M.k * M.Ihat), ← mul_add, pledge_identity hT c hf hg]
  let G (x : ℝ) := Real.exp (M.k * x) * M.Fbi (p * Real.exp (M.r * x)) *
    Real.exp (c * ∫ y in (0:ℝ)..x, H y)
  have rev : (∫ x in (0:ℝ)..T, G x) = ∫ x in (0:ℝ)..T, G (T - x) := by
    rw [intervalIntegral.integral_comp_sub_left G T, sub_self, sub_zero]
  congr 1
  rw [rev, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only [f, G]
  rw [intervalIntegral.integral_comp_sub_left H T, sub_self, ← mul_assoc, ← mul_assoc,
    ← Real.exp_add, show -M.k * T + M.k * (T - x) = -M.k * x by ring]
