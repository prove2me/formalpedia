-- Prove2me | solution 1 for InventoryExperimentBias.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:15:38.124041+00:00
-- url     : https://prove2.me/submissions/b9ba6346-ee9c-48c9-9bf5-1ca9bb11506f

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

open InventoryExperimentBias MeasureTheory Filter Topology

universe u

private lemma total_pos {N T : ℕ} (M : System N T) (n : Fin N) : 0 < M.totalMargin n :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (M.price_gt_cost n)) (M.holdingCost_nonneg n)

private lemma support_ae {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {m a : ℝ} (h : HasUniformLaw P X m a) : ∀ᵐ ω ∂P, m - a ≤ X ω := by
  apply ae_of_ae_map h.1.aemeasurable (p := fun x => m - a ≤ x)
  rw [h.2, uniformMeasure, ae_iff, Measure.smul_apply]
  have hs : ∀ᵐ x ∂volume.restrict (Set.Icc (m - a) (m + a)), m - a ≤ x :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hx.1
  rw [ae_iff] at hs
  rw [hs, smul_zero]

section
variable {N T : ℕ} {M : System N T} {Omega : Type u} [MeasurableSpace Omega]
  {R : InventoryRun M Omega}

private lemma affine (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) :
    ∀ W n t, ∀ᵐ omega ∂(R.P), R.orderUpTo W n t omega = affineTarget S.uniform W n t := by
  intro W n t
  have hs : ∀ᵐ ω ∂(R.P), ∀ s, S.uniform.trueMean n s - S.uniform.range n s ≤ R.demand n s ω :=
    ae_all_iff.mpr fun s => support_ae (S.uniform.trueDemandLaw n s)
  filter_upwards [hs] with ω hω
  have hpos (s : Fin T) : 0 ≤ affineTarget S.uniform W n s := by
    have hp := mul_nonneg (S.uniform.range_pos n s).le (div_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr (S.policy.multiplier_margin W s n).le))
      (total_pos M n).le)
    unfold affineTarget
    linarith only [hp, hA1.1 W n s]
  obtain ⟨k,hk⟩ := t
  induction k with
  | zero =>
    rw [S.policy.orderUpTo_eq, hRun.initial_zero, max_eq_right (hpos _)]
  | succ k ih =>
    let s : Fin T := ⟨k, by omega⟩
    rw [S.policy.orderUpTo_eq, max_eq_right]
    change R.inventory W n (s.val + 1) ω ≤ _
    rw [hRun.lost_sales_transition, show R.orderUpTo W n s ω = _ from ih s.isLt]
    exact max_le (by linarith only [hω s, hA1.2 W n s hk]) (hpos _)

private lemma telescope (hRun : IsInventoryRun R) (W : Assignment N T) (ω : Omega) :
    totalReward R W ω = ∑ n, ∑ t, M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) := by
  unfold totalReward
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  have h : (∑ t : Fin T, (R.inventory W n (t.val + 1) ω - R.inventory W n t.val ω)) =
      R.inventory W n T ω := by
    rw [Fin.sum_univ_eq_sum_range (fun k => R.inventory W n (k+1) ω - R.inventory W n k ω),
      Finset.sum_range_sub (fun k => R.inventory W n k ω), hRun.initial_zero, sub_zero]
  rw [← h, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [hRun.lost_sales_transition]
  unfold periodReward System.positiveReward System.margin System.totalMargin
  rcases le_total (R.orderUpTo W n t ω) (R.demand n t ω) with h|h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

private lemma global_eq (hRun : IsInventoryRun R) (S : ScenarioOneData R) :
    gte R = globalRplusContrast S := by
  have he (W : Assignment N T) : expectedTotalReward R W =
      ∑ n, ∑ t, expectedPositiveRewardAt S W n t := by
    simp only [expectedTotalReward, telescope hRun, expectedPositiveRewardAt]
    rw [integral_finsetSum _ (fun n _ => integrable_finsetSum _
      (fun t _ => S.positiveReward_integrable W n t))]
    exact Finset.sum_congr rfl fun n _ => integral_finsetSum _
      (fun t _ => S.positiveReward_integrable W n t)
  simp only [gte, globalRplusContrast, he, Finset.sum_sub_distrib]

private lemma uniform_leftover {P : Measure Omega} {X : Omega → ℝ} {m a : ℝ}
    (hd : HasUniformLaw P X m a) (ha : 0 < a) (s : ℝ) (hs : s ≤ m + a) :
    (∫ ω, max (s-X ω) 0 ∂P) = (max (s - (m-a)) 0)^2 / (4*a) := by
  have hc : Continuous (fun d : ℝ => max (s-d) 0) := by fun_prop
  rw [← integral_map hd.1.aemeasurable hc.aestronglyMeasurable, hd.2, uniformMeasure,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  by_cases h : m - a ≤ s
  · have he : (∫ d in Set.Icc (m-a) (m+a), max (s-d) 0) = (∫ d in (m-a)..s, s-d) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Iic s)
        (μ := volume.restrict (Set.Icc (m-a) (m+a))) (f := fun d => max (s-d) 0)
        (fun d hd' => max_eq_right (sub_nonpos.mpr (le_of_not_ge hd'))),
        Measure.restrict_restrict measurableSet_Iic,
        show Set.Iic s ∩ Set.Icc (m-a) (m+a) = Set.Icc (m-a) s from by
          ext d; simp; grind]
      rw [setIntegral_congr_fun measurableSet_Icc (g := fun d => s-d)
        (fun d hd' => max_eq_left (sub_nonneg.mpr hd'.2)), integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le h]
    rw [he, intervalIntegral.integral_sub (g := fun d : ℝ => d) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id,
      smul_eq_mul, max_eq_left (sub_nonneg.mpr h)]
    field_simp
    ring
  · rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ))
      (fun d hd' => max_eq_right (sub_nonpos.mpr ((le_of_not_ge h).trans hd'.1))),
      max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    simp

private noncomputable def err (S : ScenarioOneData R) (w : Bool) :=
  if w then S.Delta1 else S.Delta0

private lemma err_le (S : ScenarioOneData R) (w : Bool) : err S w ≤ 0 := by
  cases w
  · exact S.Delta0_lt_Delta1.le.trans S.Delta1_nonpos
  · exact S.Delta1_nonpos

private noncomputable def zed (M : System N T) (n : Fin N) (x l : ℝ) :=
  x + 2 * (M.margin n - l) / M.totalMargin n

private lemma zed_mono (n : Fin N) {x y a b : ℝ} (hx : x ≤ y) (hl : a ≤ b) :
    zed M n x b ≤ zed M n y a :=
  add_le_add hx (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) (by norm_num)) (total_pos M n).le)

private lemma zed_lt (n : Fin N) {x y a b : ℝ} (hx : x ≤ y) (hl : a < b) :
    zed M n x b < zed M n y a :=
  add_lt_add_of_le_of_lt hx (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (sub_lt_sub_left hl _) (by norm_num)) (total_pos M n))

private lemma zed_bound (n : Fin N) {x a : ℝ} (hx : x ≤ 0) (ha : 0 ≤ a) :
    M.totalMargin n * max (zed M n x a) 0 ≤ 2 * M.margin n := by
  have hp := total_pos M n
  rw [mul_comm, ← le_div_iff₀ hp]
  apply max_le
  · simpa only [zed,zero_add,sub_zero] using zed_mono (M := M) n hx ha
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (M.price_gt_cost n).le)) hp.le

private noncomputable def z (S : ScenarioOneData R) (W : Assignment N T) (n : Fin N) (t : Fin T) :=
  zed M n (err S (W n t)) (S.uniform.multiplier W t)

private lemma target_eq (S : ScenarioOneData R) (W : Assignment N T) (n : Fin N) (t : Fin T) :
    affineTarget S.uniform W n t = S.uniform.trueMean n t - S.uniform.range n t +
      S.uniform.range n t * z S W n t := by
  rw [affineTarget, S.forecast_affine]
  unfold z zed err
  ring

private lemma stock_eq (S : ScenarioOneData R) (x : ℝ) (n : Fin N) (t : Fin T) :
    S.stockAt x n t = S.uniform.trueMean n t - S.uniform.range n t +
      S.uniform.range n t * zed M n x (S.multiplierAt x t) := by
  rw [S.stockAt_affine]
  simp only [System.criticalRatio, System.inverseTotalMargin, zed, div_eq_mul_inv]
  ring

private lemma target_kkt (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (W : Assignment N T) (t : Fin T) :
    (∑ n, affineTarget S.uniform W n t) ≤ M.capacity ∧
    S.uniform.multiplier W t * (M.capacity - ∑ n, affineTarget S.uniform W n t) = 0 := by
  have h := ae_all_iff.mpr fun n => affine hRun S hA1 W n t
  obtain ⟨ω,hω⟩ := h.exists
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun n _ => hω n)
  rw [← he]
  exact ⟨S.policy.capacity W t ω, S.policy.complementary_slackness W t ω⟩

private lemma mul_mono (hN : 0 < N) (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (W V : Assignment N T) (t : Fin T)
    (h : ∀ n, err S (W n t) ≤ err S (V n t)) :
    S.uniform.multiplier W t ≤ S.uniform.multiplier V t := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  by_contra! hl
  have hp := (S.policy.multiplier_nonneg V t).trans_lt hl
  have hk := (target_kkt hRun S hA1 W t).2
  have he := (mul_eq_zero.mp hk).resolve_left hp.ne'
  have hlt : (∑ n, affineTarget S.uniform W n t) < ∑ n, affineTarget S.uniform V n t := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro n _
    rw [target_eq, target_eq]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (zed_lt n (h n) hl) (S.uniform.range_pos n t)) _
  linarith only [hlt,he,(target_kkt hRun S hA1 V t).1]

private lemma global_mul (hN : 0 < N) (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (w : Bool) (t : Fin T) :
    S.uniform.multiplier (globalAssignment N T w) t = S.multiplierAt (err S w) t := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let W := globalAssignment N T w
  obtain ⟨ha,hb⟩ := target_kkt hRun S hA1 W t
  have hc := S.stockAt_capacity (err S w) t
  rcases lt_trichotomy (S.uniform.multiplier W t) (S.multiplierAt (err S w) t) with hl|hl|hl
  · have hp := (S.policy.multiplier_nonneg W t).trans_lt hl
    have he := (mul_eq_zero.mp (S.stockAt_complementary _ _)).resolve_left hp.ne'
    have ht : (∑ n, S.stockAt (err S w) n t) < ∑ n, affineTarget S.uniform W n t := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro n _
      rw [stock_eq, target_eq]
      apply add_lt_add_right
      exact mul_lt_mul_of_pos_left (zed_lt n le_rfl hl) (S.uniform.range_pos n t)
    linarith only [ht,ha,he]
  · exact hl
  · have hp := (S.multiplierAt_nonneg _ _).trans_lt hl
    have he := (mul_eq_zero.mp hb).resolve_left hp.ne'
    have ht : (∑ n, affineTarget S.uniform W n t) < ∑ n, S.stockAt (err S w) n t := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro n _
      rw [stock_eq, target_eq]
      apply add_lt_add_right
      exact mul_lt_mul_of_pos_left (zed_lt n le_rfl hl) (S.uniform.range_pos n t)
    linarith only [ht,hc,he]

private lemma leftover_eq (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (W : Assignment N T) (n : Fin N) (t : Fin T) :
    expectedLeftoverAt S W n t = S.uniform.range n t * (max (z S W n t) 0)^2 / 4 := by
  have hp := S.uniform.range_pos n t
  have hz := zed_bound (M := M) n (err_le S (W n t)) (S.policy.multiplier_nonneg W t)
  change M.totalMargin n * max (z S W n t) 0 ≤ _ at hz
  have hm : M.margin n ≤ M.totalMargin n := le_add_of_nonneg_right (M.holdingCost_nonneg n)
  have h2 : z S W n t ≤ 2 := by
    apply (le_max_left _ 0).trans
    apply le_of_mul_le_mul_left _ (total_pos M n)
    linarith only [hz,hm]
  have hu : affineTarget S.uniform W n t ≤ S.uniform.trueMean n t + S.uniform.range n t := by
    rw [target_eq]
    linarith only [mul_le_mul_of_nonneg_left h2 hp.le]
  unfold expectedLeftoverAt
  calc
    _ = ∫ ω, max (affineTarget S.uniform W n t - R.demand n t ω) 0 ∂(R.P) := by
      apply integral_congr_ae
      filter_upwards [affine hRun S hA1 W n t] with ω hω
      rw [hω]
    _ = _ := by
      rw [uniform_leftover (S.uniform.trueDemandLaw n t) hp _ hu, target_eq, add_sub_cancel_left,
        show max (S.uniform.range n t * z S W n t) 0 = S.uniform.range n t * max (z S W n t) 0 by
          rw [mul_max_of_nonneg _ _ hp.le, mul_zero]]
      field_simp

private lemma reward_eq (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (W : Assignment N T) (n : Fin N) (t : Fin T) :
    expectedPositiveRewardAt S W n t = M.margin n * affineTarget S.uniform W n t -
      M.totalMargin n * (S.uniform.range n t * (max (z S W n t) 0)^2 / 4) := by
  rw [← leftover_eq hRun S hA1 W n t]
  have hs : Integrable (fun ω => M.margin n * R.orderUpTo W n t ω) R.P := by
    apply (integrable_const (M.margin n * affineTarget S.uniform W n t)).congr
    filter_upwards [affine hRun S hA1 W n t] with ω hω
    rw [hω]
  unfold expectedPositiveRewardAt System.positiveReward expectedLeftoverAt
  rw [integral_sub hs ((S.leftover_integrable W n t).const_mul _),
    integral_const_mul (M.totalMargin n)]
  congr 1
  have he : (fun ω => M.margin n * R.orderUpTo W n t ω) =ᵐ[R.P]
      (fun _ => M.margin n * affineTarget S.uniform W n t) := by
    filter_upwards [affine hRun S hA1 W n t] with ω hω
    rw [hω]
  rw [integral_congr_ae he]
  simp

private lemma reward_lower (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (W V : Assignment N T) (n : Fin N) (t : Fin T) :
    (M.margin n - M.totalMargin n * max (z S W n t) 0 / 2) *
      (affineTarget S.uniform W n t - affineTarget S.uniform V n t) ≤
        expectedPositiveRewardAt S W n t - expectedPositiveRewardAt S V n t := by
  rw [reward_eq hRun S hA1, reward_eq hRun S hA1, target_eq, target_eq]
  have lower (x y : ℝ) : 2 * max x 0 * (y-x) ≤ (max y 0)^2 - (max x 0)^2 := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h]
      linarith only [sq_nonneg (max y 0 - x), mul_le_mul_of_nonneg_left (le_max_left y 0) h]
    · rw [max_eq_right h]; nlinarith [sq_nonneg (max y 0)]
  linarith only [mul_le_mul_of_nonneg_left (lower (z S W n t) (z S V n t))
    (mul_pos (total_pos M n) (S.uniform.range_pos n t)).le]

private lemma reward_mono (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (W V : Assignment N T) (n : Fin N) (t : Fin T)
    (h : z S V n t ≤ z S W n t) :
    expectedPositiveRewardAt S V n t ≤ expectedPositiveRewardAt S W n t := by
  have hz := zed_bound (M := M) n (err_le S (W n t)) (S.policy.multiplier_nonneg W t)
  change M.totalMargin n * max (z S W n t) 0 ≤ _ at hz
  apply sub_nonneg.mp
  refine le_trans (mul_nonneg (by linarith only [hz]) ?_) (reward_lower hRun S hA1 W V n t)
  rw [target_eq,target_eq]
  exact sub_nonneg.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (S.uniform.range_pos _ _).le))

private lemma period_gain (hN : 0 < N) (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (t : Fin T) (hc : StructuralCase S S.Delta1 t) :
    0 ≤ ∑ n, (expectedPositiveRewardAt S (globalAssignment N T true) n t -
      expectedPositiveRewardAt S (globalAssignment N T false) n t) := by
  let W := globalAssignment N T true
  let V := globalAssignment N T false
  let L := S.uniform.multiplier W t
  let l := S.uniform.multiplier V t
  have he : L = S.multiplierAt S.Delta1 t := global_mul hN hRun S hA1 true t
  have hl : l ≤ L := mul_mono hN hRun S hA1 V W t (fun _ => S.Delta0_lt_Delta1.le)
  rcases hc with hc | ⟨hp,_,hc⟩
  · have h0 : L ≤ l := (he.trans hc.1).le.trans (S.policy.multiplier_nonneg V t)
    exact Finset.sum_nonneg fun n _ => sub_nonneg.mpr
      (reward_mono hRun S hA1 W V n t (zed_mono n S.Delta0_lt_Delta1.le h0))
  have hL : 0 < L := he.symm ▸ hp
  let d := S.Delta1 - S.Delta0
  have hd : 0 < d := sub_pos.mpr S.Delta0_lt_Delta1
  let q := 2 * (L-l) / d
  have hq : 0 ≤ q := div_nonneg (by linarith only [hl]) hd.le
  let f n := affineTarget S.uniform W n t - affineTarget S.uniform V n t
  have hf : 0 ≤ ∑ n, f n := by
    dsimp [f]
    rw [Finset.sum_sub_distrib]
    have h := (mul_eq_zero.mp (target_kkt hRun S hA1 W t).2).resolve_left hL.ne'
    linarith only [h,(target_kkt hRun S hA1 V t).1]
  have hm (n : Fin N) : q * f n ≤ M.totalMargin n * f n := by
    have ht := total_pos M n
    have eq : f n = S.uniform.range n t * d / M.totalMargin n * (M.totalMargin n - q) := by
      dsimp only [f]
      rw [target_eq,target_eq]
      change _ + _ * zed M n S.Delta1 L - (_ + _ * zed M n S.Delta0 l) = _
      have eqd : d = S.Delta1 - S.Delta0 := rfl
      unfold zed q
      field_simp
      rw [eqd]
      ring
    have nn := mul_nonneg (div_pos (mul_pos (S.uniform.range_pos n t) hd) ht).le
      (sq_nonneg (M.totalMargin n - q))
    rw [eq]
    linarith only [nn]
  have hs : 0 ≤ ∑ n, M.totalMargin n * f n := by
    apply le_trans _ (Finset.sum_le_sum (fun n _ => hm n))
    rw [← Finset.mul_sum]
    exact mul_nonneg hq hf
  have hmain (n : Fin N) : L * f n - S.Delta1 / 2 * (M.totalMargin n * f n) ≤
      expectedPositiveRewardAt S W n t - expectedPositiveRewardAt S V n t := by
    have hz : 0 < z S W n t := by
      have h := hc n
      rw [stock_eq, ← he] at h
      change 0 < zed M n S.Delta1 L
      exact pos_of_mul_pos_right (by linarith only [h] :
        0 < S.uniform.range n t * zed M n S.Delta1 L) (S.uniform.range_pos _ _).le
    have hlin : M.margin n - M.totalMargin n * max (z S W n t) 0 / 2 =
        L - S.Delta1 / 2 * M.totalMargin n := by
      rw [max_eq_left hz.le]
      change M.margin n - M.totalMargin n * zed M n S.Delta1 L / 2 = _
      have ht := total_pos M n
      unfold zed
      field_simp
      ring
    have h := reward_lower hRun S hA1 W V n t
    rw [hlin] at h
    change _ ≤ _
    dsimp only [f]
    linarith only [h]
  apply le_trans _ (Finset.sum_le_sum (fun n _ => hmain n))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg S.Delta1_nonpos (by norm_num)) hs).trans (mul_nonneg hL.le hf))

end

theorem solution {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S)
    (threshold : Fin T → ℝ) (common : ℝ)
    (hthreshold : (∀ t, threshold t < 0) ∧ IsCommonLower threshold common ∧ common < 0 ∧
      ∀ t Delta, common < Delta → Delta ≤ 0 → StructuralCase S Delta t) :
    gte R = globalRplusContrast S ∧
      (common < S.Delta0 → S.Delta0 < S.Delta1 → S.Delta1 ≤ 0 → 0 ≤ gte R) := by
  refine ⟨global_eq hRun S, ?_⟩
  intro h0 h1 h2
  rw [global_eq hRun S, globalRplusContrast, Finset.sum_comm]
  exact div_nonneg (Finset.sum_nonneg fun t _ => period_gain hN hRun S hA1 t
    (hthreshold.2.2.2 t _ (h0.trans h1) h2)) (by positivity)
