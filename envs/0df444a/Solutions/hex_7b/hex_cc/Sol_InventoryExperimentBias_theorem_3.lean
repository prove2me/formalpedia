-- Prove2me | solution 1 for InventoryExperimentBias.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:15:35.062597+00:00
-- url     : https://prove2.me/submissions/9a9f7d20-381a-4fbf-a9ca-f5460b2dcc4a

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

private noncomputable def score (E : Experiment N T) (w : Bool) : ℝ :=
  if w then 1 / E.p else -1 / (1 - E.p)

private noncomputable def cell (E : Experiment N T) (weight : Assignment N T → ℝ)
    (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ) :=
  ∑ W, weight W * (score E (W n t) * f W)

private lemma cell_sub (E : Experiment N T) (weight : Assignment N T → ℝ)
    (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ) :
    cell E weight n t f = conditionalAssignmentExpectation E weight n t true f -
      conditionalAssignmentExpectation E weight n t false f := by
  unfold cell conditionalAssignmentExpectation
  rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro W _
  cases hw : W n t <;> simp [score, hw] <;> ring

private lemma observed (hRun : IsInventoryRun R) (W : Assignment N T) (n : Fin N) (t : Fin T)
    (hl : ∀ s, Integrable (fun ω => max (R.orderUpTo W n s ω - R.demand n s ω) 0) R.P)
    (hr : Integrable (fun ω => M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω)) R.P) :
    (∫ ω, experimentalReward R W n t ω ∂(R.P)) =
      (∫ ω, M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) ∂(R.P)) +
      M.orderCost n * (∫ ω, R.inventory W n t.val ω ∂(R.P)) -
      (if t.val + 1 < T then M.orderCost n * (∫ ω, max (R.orderUpTo W n t ω - R.demand n t ω) 0 ∂(R.P)) else 0) := by
  have hi : Integrable (R.inventory W n t.val) R.P := by
    obtain ⟨k,hk⟩ := t
    cases k with
    | zero => simp [show R.inventory W n 0 = fun _ => 0 from funext (hRun.initial_zero W n)]
    | succ k =>
      let s : Fin T := ⟨k,by omega⟩
      change Integrable (R.inventory W n (s.val+1)) R.P
      rw [funext (hRun.lost_sales_transition W n s)]
      exact hl s
  have ht : Integrable (fun ω => if t.val+1 < T then M.orderCost n *
      max (R.orderUpTo W n t ω - R.demand n t ω) 0 else 0) R.P := by
    by_cases h : t.val+1 < T
    · simp only [h, if_true]; exact (hl t).const_mul _
    · simp [h]
  have eq (ω : Omega) : experimentalReward R W n t ω =
      M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) +
        M.orderCost n * R.inventory W n t.val ω -
        (if t.val+1 < T then M.orderCost n * max (R.orderUpTo W n t ω - R.demand n t ω) 0 else 0) := by
    have he : min (R.orderUpTo W n t ω) (R.demand n t ω) =
        R.orderUpTo W n t ω - max (R.orderUpTo W n t ω - R.demand n t ω) 0 := by
      rcases le_total (R.orderUpTo W n t ω) (R.demand n t ω) with h|h
      · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
      · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]; ring
    unfold experimentalReward periodReward System.positiveReward System.totalMargin System.margin
    rw [he]
    by_cases h : t.val+1 < T
    · rw [if_neg h.ne, if_pos h]; ring
    · have hh : t.val+1 = T := by omega
      rw [if_pos hh, if_neg h, show R.inventory W n T ω = _ from hh ▸ hRun.lost_sales_transition W n t ω]
      ring
  simp only [eq]
  rw [integral_sub (f := fun ω => M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) +
      M.orderCost n * R.inventory W n t.val ω) (hr.add (hi.const_mul _)) ht, integral_add hr (hi.const_mul _),
    integral_const_mul (M.orderCost n)]
  split_ifs with h
  · simp only [h, if_true, integral_const_mul]
  · simp [h]

private lemma weighted (hRun : IsInventoryRun R) (E : Experiment N T)
    (W : Assignment N T) (n : Fin N)
    (hl : ∀ s, Integrable (fun ω => max (R.orderUpTo W n s ω - R.demand n s ω) 0) R.P)
    (hr : ∀ s, Integrable (fun ω => M.positiveReward n (R.orderUpTo W n s ω) (R.demand n s ω)) R.P) :
    (∑ t, score E (W n t) * (∫ ω, experimentalReward R W n t ω ∂(R.P))) =
    ∑ t, (score E (W n t) * (∫ ω, M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) ∂(R.P)) -
      if h : t.val+1 < T then M.orderCost n *
        ((score E (W n t) - score E (W n ⟨t.val+1,h⟩)) *
          (∫ ω, max (R.orderUpTo W n t ω - R.demand n t ω) 0 ∂(R.P))) else 0) := by
  let f (k : ℕ) := if h : k < T then score E (W n ⟨k,h⟩) * M.orderCost n *
    (∫ ω, R.inventory W n k ω ∂(R.P)) else 0
  have hsum : (∑ t : Fin T, (f (t.val+1) - f t.val)) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1)-f k), Finset.sum_range_sub]
    simp [f, hRun.initial_zero]
  rw [eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ hsum
  apply Finset.sum_congr rfl
  intro t _
  rw [observed hRun W n t hl (hr t)]
  simp only [f, dif_pos t.isLt, Fin.eta, hRun.lost_sales_transition]
  by_cases h : t.val+1 < T
  · rw [if_pos h, dif_pos h, dif_pos h]; ring
  · rw [if_neg h, dif_neg h, dif_neg h]; ring

private lemma ipw_eq (hRun : IsInventoryRun R) (E : Experiment N T) (weight : Assignment N T → ℝ)
    (hl : ∀ W n s, Integrable (fun ω => max (R.orderUpTo W n s ω - R.demand n s ω) 0) R.P)
    (hr : ∀ W n s, Integrable (fun ω => M.positiveReward n (R.orderUpTo W n s ω) (R.demand n s ω)) R.P) :
    expectedIPW E R weight = (∑ n, ∑ t,
      (cell E weight n t (fun W => ∫ ω, M.positiveReward n (R.orderUpTo W n t ω) (R.demand n t ω) ∂(R.P)) -
      if h : t.val+1 < T then M.orderCost n *
        (cell E weight n t (fun W => ∫ ω, max (R.orderUpTo W n t ω - R.demand n t ω) 0 ∂(R.P)) -
         cell E weight n ⟨t.val+1,h⟩ (fun W => ∫ ω, max (R.orderUpTo W n t ω - R.demand n t ω) 0 ∂(R.P)))
      else 0)) / ((N:ℝ)*T) := by
  have eq (w : Bool) (y : ℝ) : (if w then y / E.p else -y / (1-E.p)) = score E w * y := by
    cases w <;> simp [score] <;> ring
  unfold expectedIPW
  congr 1
  simp only [eq, weighted hRun E _ _ (hl _ _) (hr _ _), Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  unfold cell
  by_cases h : t.val+1 < T
  · simp only [dif_pos h, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun W _ => by ring
  · simp [h]

private lemma bias_eq (hRun : IsInventoryRun R) (S : ScenarioOneData R) (E : Experiment N T)
    (weight : Assignment N T → ℝ) :
    designBias E R weight = conditionalRplusFormula S E weight -
      (∑ n, ∑ t, if h : t.val+1 < T then M.orderCost n *
        (cell E weight n t (fun W => expectedLeftoverAt S W n t) -
          cell E weight n ⟨t.val+1,h⟩ (fun W => expectedLeftoverAt S W n t)) else 0) / ((N:ℝ)*T) := by
  rw [designBias, global_eq hRun S, ipw_eq hRun E weight S.leftover_integrable S.positiveReward_integrable]
  unfold conditionalRplusFormula globalRplusContrast expectedLeftoverAt expectedPositiveRewardAt
  rw [← sub_div, ← sub_div]
  congr 1
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro t _
  rw [cell_sub]
  ring

private noncomputable def mass {k : ℕ} (p : ℝ) (z : Fin k → Bool) :=
  ∏ i, bernoulliMass p (z i)

private lemma mass_total (k : ℕ) (p : ℝ) : (∑ z : Fin k → Bool, mass p z) = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin k) (b : Bool) => bernoulliMass p b)]
  simp [Fintype.sum_bool, bernoulliMass]

private lemma resample {A : Type} [Fintype A] {k : ℕ} (p : A → ℝ)
    (hp : ∑ b, p b = 1) (i : Fin k) (f : (Fin k → A) → ℝ) :
    (∑ z, (∏ j, p (z j)) * f z) = ∑ z, (∏ j, p (z j)) * ∑ b, p b * f (Function.update z i b) := by
  let swap (v : (Fin k → A) × A) := (Function.update v.1 i v.2, v.1 i)
  have invol : Function.Involutive swap := by
    intro v
    simp [swap]
  let g (v : (Fin k → A) × A) := (∏ j, p (v.1 j)) * (p v.2 * f v.1)
  have he : (∑ v, g v) = ∑ v : (Fin k → A) × A,
      (∏ j, p (v.1 j)) * (p v.2 * f (Function.update v.1 i v.2)) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective swap invol.bijective) g]
    apply Finset.sum_congr rfl
    rintro ⟨z,b⟩ _
    change (∏ j, p (Function.update z i b j)) * (p (z i) * f (Function.update z i b)) =
      (∏ j, p (z j)) * (p b * f (Function.update z i b))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => p (z j)) (Finset.mem_univ i), Function.update_self]
    have hh : (∏ j ∈ Finset.univ.erase i, p (Function.update z i b j)) =
        ∏ j ∈ Finset.univ.erase i, p (z j) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [hh]
    ring
  simpa only [g, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, hp, one_mul] using he

private lemma mass_cell {k : ℕ} (E : Experiment N T) (i : Fin k)
    (f : (Fin k → Bool) → ℝ) :
    (∑ z, mass E.p z * (score E (z i) * f z)) =
       ∑ z, mass E.p z * (f (Function.update z i true) - f (Function.update z i false)) := by
  have hp : ∑ b, bernoulliMass E.p b = 1 := by simp [Fintype.sum_bool,bernoulliMass]
  unfold mass
  rw [resample _ hp i (fun z => score E (z i) * f z)]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  simp only [Fintype.sum_bool,Function.update_self]
  have h1 := E.p_pos.ne'
  have h2 := (sub_pos.mpr E.p_lt_one).ne'
  simp [score, bernoulliMass]
  field_simp
  <;> ring

private lemma mass_pos {k : ℕ} (E : Experiment N T) (z : Fin k → Bool) : 0 ≤ mass E.p z := by
  apply Finset.prod_nonneg
  intro i _
  unfold bernoulliMass
  split
  · exact E.p_pos.le
  · exact (sub_pos.mpr E.p_lt_one).le

private lemma ir_cell (E : Experiment N T) (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ) :
    cell E (irWeight N T E.p) n t f =
      ∑ z : Fin N → Bool, mass E.p z * (score E (z n) * f (fun i _ => z i)) := by
  simp only [cell,irWeight,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [mass, mul_ite, ite_mul]

private lemma ir_bias (hRun : IsInventoryRun R) (S : ScenarioOneData R) (E : Experiment N T) :
    designBias E R (irWeight N T E.p) = conditionalRplusFormula S E (irWeight N T E.p) := by
  rw [bias_eq hRun S]
  simp only [ir_cell, sub_self, mul_zero, dite_eq_ite, ite_self, Finset.sum_const_zero, zero_div, sub_zero]

private def LocalAt (f : Assignment N T → ℝ) (t : Fin T) :=
  ∀ W V : Assignment N T, (∀ n, W n t = V n t) → f W = f V

private lemma z_local (hN : 0 < N) (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (n : Fin N) (t : Fin T) : LocalAt (fun W => z S W n t) t := by
  intro W V h
  have he : S.uniform.multiplier W t = S.uniform.multiplier V t := le_antisymm
    (mul_mono hN hRun S hA1 W V t (fun i => (congrArg (err S) (h i)).le))
    (mul_mono hN hRun S hA1 V W t (fun i => (congrArg (err S) (h i)).ge))
  simp only [z, he, h n]

private lemma leftover_local (hN : 0 < N) (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (n : Fin N) (t : Fin T) :
    LocalAt (fun W => expectedLeftoverAt S W n t) t := by
  intro W V h
  simp only [leftover_eq hRun S hA1, z_local hN hRun S hA1 n t W V h]

private lemma reward_local (hN : 0 < N) (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (n : Fin N) (t : Fin T) :
    LocalAt (fun W => expectedPositiveRewardAt S W n t) t := by
  intro W V h
  simp only [reward_eq hRun S hA1, target_eq, z_local hN hRun S hA1 n t W V h]

private lemma pr_resample (E : Experiment N T) (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ) :
    cell E (prWeight N T E.p) n t f =
      ∑ y : Fin T → Fin N → Bool, (∏ s, mass E.p (y s)) *
        ∑ z : Fin N → Bool, mass E.p z * (score E (z n) * f (fun i s => Function.update y t z s i)) := by
  let flip : Assignment N T ≃ (Fin T → Fin N → Bool) :=
    ⟨fun W s i => W i s, fun y i s => y s i, fun _ => rfl, fun _ => rfl⟩
  unfold cell
  rw [← Equiv.sum_comp flip.symm]
  have he (y : Fin T → Fin N → Bool) : prWeight N T E.p (flip.symm y) = ∏ s, mass E.p (y s) := by
    unfold prWeight mass
    rw [Finset.prod_comm]
    rfl
  simp only [he]
  change (∑ y : Fin T → Fin N → Bool, (∏ s, mass E.p (y s)) *
    (score E (y t n) * f (fun i s => y s i))) = _
  rw [resample _ (mass_total N E.p) t (fun y => score E (y t n) * f (fun i s => y s i))]
  simp only [Function.update_self]

private lemma pr_cell (E : Experiment N T) (n : Fin N) (t : Fin T) (f : Assignment N T → ℝ)
    (hf : LocalAt f t) : cell E (prWeight N T E.p) n t f = cell E (irWeight N T E.p) n t f := by
  rw [pr_resample,ir_cell]
  have he (y : Fin T → Fin N → Bool) (z : Fin N → Bool) :
      f (fun i s => Function.update y t z s i) = f (fun i _ => z i) :=
    hf _ _ (fun i => by simp)
  simp only [he, ← Finset.sum_mul]
  rw [← Fintype.prod_sum (fun (_ : Fin T) (z : Fin N → Bool) => mass E.p z)]
  simp [mass_total]

private lemma pr_lag (E : Experiment N T) (n : Fin N) (t s : Fin T) (h : s ≠ t)
    (f : Assignment N T → ℝ) (hf : LocalAt f t) : cell E (prWeight N T E.p) n s f = 0 := by
  rw [pr_resample]
  apply Finset.sum_eq_zero
  intro y _
  have he (z : Fin N → Bool) : f (fun i k => Function.update y s z k i) = f (fun i k => y k i) :=
    hf _ _ (fun i => by rw [Function.update_of_ne (Ne.symm h)])
  simp only [he]
  rw [mass_cell E n (fun _ => f (fun i k => y k i))]
  simp

private lemma pr_nonneg (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (E : Experiment N T) (n : Fin N) (t : Fin T) :
    0 ≤ cell E (irWeight N T E.p) n t (fun W => expectedLeftoverAt S W n t) := by
  rw [ir_cell,mass_cell E n (fun z => expectedLeftoverAt S (fun i _ => z i) n t)]
  apply Finset.sum_nonneg
  intro y _
  apply mul_nonneg (mass_pos E y)
  let W : Assignment N T := fun i _ => Function.update y n true i
  let V : Assignment N T := fun i _ => Function.update y n false i
  have hz : z S V n t ≤ z S W n t := by
    by_contra! h
    have hl : S.uniform.multiplier V t < S.uniform.multiplier W t := by
      by_contra! hl
      apply h.not_ge
      exact zed_mono n (by simpa [V,W,err] using S.Delta0_lt_Delta1.le) hl
    have hp := (S.policy.multiplier_nonneg V t).trans_lt hl
    have he := (mul_eq_zero.mp (target_kkt hRun S hA1 W t).2).resolve_left hp.ne'
    let : Nonempty (Fin N) := ⟨n⟩
    have ht : (∑ i, affineTarget S.uniform W i t) < ∑ i, affineTarget S.uniform V i t := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      rw [target_eq,target_eq]
      apply add_lt_add_right
      apply mul_lt_mul_of_pos_left _ (S.uniform.range_pos i t)
      by_cases hh : i = n
      · subst i; exact h
      · exact zed_lt i (by simp [W,V,Function.update_of_ne hh]) hl
    linarith only [ht,he,(target_kkt hRun S hA1 V t).1]
  apply sub_nonneg.mpr
  rw [leftover_eq hRun S hA1,leftover_eq hRun S hA1]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hz le_rfl) _) (S.uniform.range_pos _ _).le)
    (by norm_num)

end

theorem solution {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R) (E : Experiment N T)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S) :
    designBias E R (prWeight N T E.p) =
        conditionalRplusFormula S E (prWeight N T E.p) -
          conditionalLeftoverFormula S E (prWeight N T E.p) ∧
      designBias E R (prWeight N T E.p) ≤ designBias E R (irWeight N T E.p) := by
  let P := prWeight N T E.p
  let I := irWeight N T E.p
  have hc : conditionalRplusFormula S E P = conditionalRplusFormula S E I := by
    unfold conditionalRplusFormula
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro t _
    have h := pr_cell E n t _ (reward_local hN hRun S hA1 n t)
    change cell E P n t _ = cell E I n t _ at h
    rw [cell_sub,cell_sub] at h
    linarith only [h]
  have he : designBias E R P = conditionalRplusFormula S E P - conditionalLeftoverFormula S E P := by
    rw [bias_eq hRun S, conditionalLeftoverFormula]
    congr 2
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t.val+1 < T
    · rw [dif_pos h,if_pos h, pr_lag E n t ⟨t.val+1,h⟩ (by simp [Fin.ext_iff]) _
        (leftover_local hN hRun S hA1 n t),sub_zero,cell_sub]
    · rw [dif_neg h,if_neg h]
  refine ⟨he, ?_⟩
  change designBias E R P ≤ designBias E R I
  rw [he,hc,ir_bias hRun S E]
  apply sub_le_self
  unfold conditionalLeftoverFormula
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro n _
  apply Finset.sum_nonneg
  intro t _
  split
  · apply mul_nonneg (M.orderCost_nonneg n)
    rw [← cell_sub, pr_cell E n t _ (leftover_local hN hRun S hA1 n t)]
    exact pr_nonneg hRun S hA1 E n t
  · exact le_rfl
