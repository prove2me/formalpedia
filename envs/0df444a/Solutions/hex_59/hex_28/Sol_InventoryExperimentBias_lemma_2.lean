-- Prove2me | solution 1 for InventoryExperimentBias.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:15:33.751596+00:00
-- url     : https://prove2.me/submissions/e9f2ec1d-6ebb-4394-a01e-a828d16e01d7

import Definitions.hex_a3.hex_28.Def_InventoryExperimentBias_ScenarioTwoAffine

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

open ProbabilityTheory
open scoped NNReal

section
variable {T : ℕ} {Omega : Type u} [MeasurableSpace Omega]
  {D : MeanFieldPrimitives T Omega}

private lemma tail_bound {N : ℕ} {P : Measure Omega} [IsProbabilityMeasure P]
    {X : Fin N → Omega → ℝ} {η : ℝ} (hη : 0 < η)
    (hi : iIndepFun X P) (hm : ∀ n, Integrable (X n) P) (hc : ∀ n, ∫ ω, X n ω ∂P = 0)
    (hb : ∀ n, ∀ᵐ ω ∂P, |X n ω| ≤ η) {e : ℝ} (he : 0 < e) :
    P.real {ω | N * e ≤ ∑ n, X n ω} ≤ (Real.exp (-(e^2)/(2*η^2)))^N := by
  let c : ℝ≥0 := (‖η - -η‖₊ / 2)^2
  have hg (n : Fin N) : HasSubgaussianMGF (X n) c P :=
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm n).aemeasurable
      ((hb n).mono fun _ h => abs_le.mp h) (hc n)
  have hh := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
    (s := Finset.univ) (c := fun _ => c) (fun n _ => hg n) (ε := N * e) (by positivity)
  have heq : (c : ℝ) = η^2 := by
    simp [c,Real.norm_eq_abs,abs_of_pos (show 0 < η+η by linarith)]
  refine hh.trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  rw [heq]
  by_cases hN : N = 0
  · simp [hN]
  · field_simp

private noncomputable def noise (S : ScenarioTwoData D) (t : Fin T) {N : ℕ}
    (W : Assignment N T) (ω : Omega) := ∑ n, S.error (W n t) n.val t ω

private lemma fixed_tail (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h4 : AssumptionFour S) {η : ℝ} (hη : 0 < η)
    (herr : ∀ w n t, ∀ᵐ ω ∂D.P, |S.error w n t ω| ≤ η) (t : Fin T)
    {N : ℕ} (W : Assignment N T) {e : ℝ} (he : 0 < e) :
    D.P.real {ω | N * e ≤ |noise S t W ω|} ≤ 2 * (Real.exp (-(e^2)/(2*η^2)))^N := by
  let X (i : Fin N) := S.error (W i t) i.val t
  have hi : iIndepFun X D.P := by
    let g (i : Fin N) (p : ℝ × ℝ) := if W i t then p.2 else p.1
    have hg (i : Fin N) : Measurable (g i) := by
      unfold g; split <;> fun_prop
    have hx := ((h4.1 t).precomp (Fin.val_injective (n := N))).comp g hg
    convert hx using 1
    funext i ω
    dsimp [X,g]
    cases W i t <;> rfl
  have hm (n : Fin N) : Integrable (X n) D.P := (hSc.1 _ _ _).1
  have hc (n : Fin N) : ∫ ω, X n ω ∂D.P = 0 := (hSc.1 _ _ _).2
  have hb (n : Fin N) : ∀ᵐ ω ∂D.P, |X n ω| ≤ η := herr _ _ _
  have hn : iIndepFun (fun i ω => -X i ω) D.P :=
    hi.comp (fun _ x => -x) (fun _ => measurable_neg)
  have h1 := tail_bound hη hi hm hc hb he
  have h2 := tail_bound hη hn (fun i => (hm i).neg) (fun i => by rw [integral_neg, hc, neg_zero])
    (fun i => by simpa only [abs_neg] using hb i) he
  have hs : {ω | N * e ≤ |noise S t W ω|} ⊆ {ω | N * e ≤ ∑ i, X i ω} ∪
      {ω | N * e ≤ ∑ i, -X i ω} := by
    intro ω h
    change N * e ≤ |∑ i, X i ω| at h
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.sum_neg_distrib]
    rw [abs_eq_max_neg,le_max_iff] at h
    exact h
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (by rw [two_mul]; exact add_le_add h1 h2))

private lemma noise_tendsto (S : ScenarioTwoData D) (hSc : ScenarioTwo S)
    (h3 : AssumptionThree S) (h4 : AssumptionFour S) (t : Fin T)
    (A : (N : ℕ) → Omega → Assignment N T) (ha : ∀ N, Measurable (A N))
    (hind : ∀ N (W : Assignment N T), IndepFun (A N) (noise S t W) D.P) :
    ∀ᵐ ω ∂D.P, Tendsto (fun N => noise S t (A N ω) ω / (N:ℝ)) atTop (𝓝 0) := by
  obtain ⟨η,hη,herr,_⟩ := h3
  let bad (e : ℝ) (N : ℕ) := {ω | N * e ≤ |noise S t (A N ω) ω|}
  have ev (e : ℝ) (he : 0 < e) : ∀ᵐ ω ∂D.P, ∀ᶠ N in atTop, ω ∉ bad e N := by
    let r := Real.exp (-(e^2)/(2*η^2))
    have hr : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
      (neg_neg_of_pos (by positivity)) (by positivity))
    have hb (N : ℕ) : D.P.real (bad e N) ≤ 2*r^N := by
      let C (W : Assignment N T) := A N ⁻¹' {W}
      let B (W : Assignment N T) := noise S t W ⁻¹' {x : ℝ | N * e ≤ |x|}
      have hp : Pairwise (Function.onFun Disjoint C) := by
        intro W V hwv
        exact Set.disjoint_left.mpr fun ω hw hv => hwv ((show A N ω = W from hw).symm.trans hv)
      have hs : (∑ W, D.P.real (C W)) = 1 := by
        rw [← measureReal_iUnion_fintype hp (fun W => (ha N) (measurableSet_singleton W)),
          show (⋃ W, C W) = Set.univ by ext; simp [C]]
        simp
      have heq : bad e N = ⋃ W, C W ∩ B W := by
        ext ω; simp [bad,C,B]
      rw [heq]
      refine (measureReal_iUnion_fintype_le _).trans ?_
      calc
        _ ≤ ∑ W, D.P.real (C W) * (2*r^N) := by
          apply Finset.sum_le_sum
          intro W _
          have h := (hind N W).measure_inter_preimage_eq_mul {W} {x : ℝ | N * e ≤ |x|}
            (measurableSet_singleton _) (measurableSet_le measurable_const measurable_id.abs)
          change D.P (C W ∩ B W) = D.P (C W) * D.P (B W) at h
          rw [measureReal_def,h,ENNReal.toReal_mul]
          exact mul_le_mul_of_nonneg_left (fixed_tail S hSc h4 hη herr t W he) ENNReal.toReal_nonneg
        _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
    have hsum := Summable.of_nonneg_of_le (fun N => measureReal_nonneg (μ := D.P) (s := bad e N)) hb
      ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left 2)
    apply ae_eventually_notMem
    have heq (N : ℕ) : D.P (bad e N) = ENNReal.ofReal (D.P.real (bad e N)) :=
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  have hs := ae_all_iff.mpr (fun k : ℕ => ev (1/((k:ℝ)+1)) (by positivity))
  filter_upwards [hs] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k, eventually_gt_atTop (0:ℕ)] with N hn hN
  rw [Real.dist_eq,sub_zero,abs_div, abs_of_pos (show (0:ℝ) < N by positivity)]
  refine lt_trans ?_ hk
  rw [div_lt_iff₀ (by positivity), mul_comm]
  exact lt_of_not_ge hn

private noncomputable def forecast (S : ScenarioTwoData D) (N : ℕ) (W : Assignment N T)
    (n : Fin N) (t : Fin T) (ω : Omega) (l : ℝ) :=
  D.trueMean n.val t + S.error (W n t) n.val t ω + D.range n.val t *
    (2 * ((finiteSystem D N).criticalRatio n - (finiteSystem D N).inverseTotalMargin n * l) - 1)

private lemma finite_affine (S : ScenarioTwoData D) (h1 : MeanFieldAssumptionOne S)
    (h3 : AssumptionThree S) : ∀ᵐ ω ∂D.P, ∀ N, 0 < N → ∀ (W : Assignment N T) n t,
    S.predictiveStock N W n t ω = forecast S N W n t ω (S.predictiveMultiplier N W t ω) := by
  refine ae_all_iff.mpr fun N => ?_
  by_cases hN : 0 < N
  · have hl := h3.choose_spec.2.2 N hN
    have hm := ae_all_iff.mpr fun W => ae_all_iff.mpr fun t => hl W t
    have hd : ∀ᵐ ω ∂D.P, ∀ (n : Fin N) (t : Fin T),
        D.trueMean n.val t - D.range n.val t ≤ D.demand n.val t ω :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun t => support_ae (D.demandLaw n.val t)
    filter_upwards [hm,hd] with ω hω hdω _ W n t
    have hp (s : Fin T) : 0 ≤ forecast S N W n s ω (S.predictiveMultiplier N W s ω) := by
      let M := finiteSystem D N
      have hq : 0 < M.criticalRatio n - M.inverseTotalMargin n * S.predictiveMultiplier N W s ω := by
        unfold System.criticalRatio System.inverseTotalMargin
        rw [div_eq_mul_inv]
        linarith only [mul_lt_mul_of_pos_right ((hω W s).2 n) (inv_pos.mpr (total_pos M n))]
      dsimp only [M] at hq
      unfold forecast
      linarith only [mul_pos (D.range_pos n.val s) hq, h1.1 N W n s ω]
    obtain ⟨k,hk⟩ := t
    induction k with
    | zero =>
      rw [S.stock_policy,(S.run_valid N).initial_zero]
      exact max_eq_right (hp _)
    | succ k ih =>
      let s : Fin T := ⟨k,by omega⟩
      rw [S.stock_policy,max_eq_right]
      · rfl
      change (S.run N).inventory W n (s.val+1) ω ≤ forecast S N W n ⟨k+1,hk⟩ ω _
      rw [(S.run_valid N).lost_sales_transition, S.run_demand, ← S.stock_is_run,
        show S.predictiveStock N W n s ω = _ from ih s.isLt]
      apply max_le _ (hp _)
      unfold forecast
      linarith only [hdω n s, h1.2 N W n s hk ω]
  · exact Eventually.of_forall fun _ hn => (hN hn).elim

private lemma forecast_mono (S : ScenarioTwoData D) {N : ℕ} (W : Assignment N T)
    (n : Fin N) (t : Fin T) (ω : Omega) {a b : ℝ} (h : a < b) :
    forecast S N W n t ω b < forecast S N W n t ω a := by
  unfold forecast
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_left _ (D.range_pos _ _)
  have hp : 0 < (finiteSystem D N).inverseTotalMargin n := inv_pos.mpr (total_pos _ _)
  linarith only [mul_lt_mul_of_pos_left h hp]

private noncomputable def excess (S : ScenarioTwoData D) (t : Fin T) {N : ℕ} (W : Assignment N T)
    (ω : Omega) (l : ℝ) := ((∑ n, forecast S N W n t ω l) - D.capacity N) / (N:ℝ)

private lemma price_limit (S : ScenarioTwoData D) (h1 : MeanFieldAssumptionOne S)
    (h3 : AssumptionThree S) (A6 : AssumptionSix D) (A7 : AssumptionSeven D)
    (h8 : AssumptionEight A6 A7) (t : Fin T) (A : (N : ℕ) → Omega → Assignment N T)
    (hnoise : ∀ᵐ ω ∂D.P, Tendsto (fun N => noise S t (A N ω) ω / (N:ℝ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂D.P, Tendsto (fun N => S.predictiveMultiplier N (A N ω) t ω)
      atTop (𝓝 (lambdaStar A6 A7 t)) := by
  filter_upwards [finite_affine S h1 h3,hnoise] with ω hs hn
  have ht (l : ℝ) (hl : 0 ≤ l) (hm : l < mStar D) :
      Tendsto (fun N => excess S t (A N ω) ω l) atTop (𝓝 (psi A6 A7 t l)) := by
    have hh := (((A6.mean_limit t).add hn).add (A7.response_limit t l hl hm)).sub A6.capacity_limit
    simpa only [excess,forecast,Finset.sum_add_distrib,sub_div,add_div,add_zero,noise,responseAverage,psi]
      using hh
  have anti (N : ℕ) (W : Assignment N T) : Antitone (excess S t W ω) := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sub_le_sub ?_ le_rfl
    apply Finset.sum_le_sum
    intro n _
    rcases hab.eq_or_lt with h|h
    · rw [h]
    · exact (forecast_mono S W n t ω h).le
  have opt (N : ℕ) (hN : 0 < N) (W : Assignment N T) :
      excess S t W ω (S.predictiveMultiplier N W t ω) ≤ 0 ∧
      (0 < S.predictiveMultiplier N W t ω → excess S t W ω (S.predictiveMultiplier N W t ω) = 0) := by
    unfold excess
    simp_rw [← hs N hN W]
    refine ⟨div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (S.capacity _ _ _ _)) (by positivity), ?_⟩
    intro hp
    have he := (mul_eq_zero.mp (S.complementary_slackness N W t ω)).resolve_left hp.ne'
    rw [sub_eq_zero.mpr (sub_eq_zero.mp he).symm,zero_div]
  obtain ⟨hc,hm,hcross⟩ := h8 t
  have hz : 0 ≤ lambdaStar A6 A7 t := le_csInf hc (fun l hl => hl.1)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : a < 0
    · exact Eventually.of_forall fun N => h.trans_le (S.multiplier_nonneg _ _ _ _)
    have hpos : 0 < psi A6 A7 t a := by
      rcases hcross with hcross|hcross
      · exact hcross.2.1 a (not_lt.mp h) ha
      · exact (h (ha.trans_eq hcross.2.1)).elim
    filter_upwards [(ht a (not_lt.mp h) (ha.trans hm)).eventually (lt_mem_nhds hpos),
      eventually_gt_atTop (0:ℕ)] with N hh hN
    exact lt_of_not_ge fun hle => hh.not_ge ((anti N (A N ω) hle).trans (opt N hN (A N ω)).1)
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between (lt_min ha hm)
    have hp := hz.trans_lt hb
    have hneg : psi A6 A7 t b < 0 := by
      rcases hcross with hcross|hcross
      · exact hcross.2.2 b hb (lt_min_iff.mp hb').2
      · exact hcross.2.2 b hp (lt_min_iff.mp hb').2
    filter_upwards [(ht b hp.le (lt_min_iff.mp hb').2).eventually (gt_mem_nhds hneg),
      eventually_gt_atTop (0:ℕ)] with N hh hN
    apply lt_trans _ (lt_min_iff.mp hb').1
    by_contra! hle
    exact hh.not_ge (((opt N hN (A N ω)).2 (hp.trans_le hle)).ge.trans (anti N (A N ω) hle))

private lemma multiplier_bound (S : ScenarioTwoData D) (h3 : AssumptionThree S)
    (N : ℕ) (hN : 0 < N) (t : Fin T) : ∀ᵐ ω ∂D.P, ∀ W,
    |S.predictiveMultiplier N W t ω| ≤ D.price 0 - D.orderCost 0 := by
  have hm := ae_all_iff.mpr fun W => h3.choose_spec.2.2 N hN W t
  filter_upwards [hm] with ω hω W
  rw [abs_of_nonneg (S.multiplier_nonneg _ _ _ _)]
  exact ((hω W).2 ⟨0,hN⟩).le

private lemma l1_limit (S : ScenarioTwoData D) (h3 : AssumptionThree S) (t : Fin T)
    (A : (N : ℕ) → Omega → Assignment N T) (ha : ∀ N, Measurable (A N)) (l : ℝ)
    (hp : ∀ᵐ ω ∂D.P, Tendsto (fun N => S.predictiveMultiplier N (A N ω) t ω) atTop (𝓝 l)) :
    Tendsto (fun N => ∫ ω, |S.predictiveMultiplier N (A N ω) t ω - l| ∂D.P) atTop (𝓝 0) := by
  let F (N : ℕ) (ω : Omega) := |S.predictiveMultiplier N (A N ω) t ω - l|
  have hm (N : ℕ) : AEStronglyMeasurable (F N) D.P := by
    have he : (fun ω => S.predictiveMultiplier N (A N ω) t ω) =
        fun ω => ∑ W, if A N ω = W then S.predictiveMultiplier N W t ω else 0 := by
      funext ω; simp
    have hm : Measurable (fun ω => S.predictiveMultiplier N (A N ω) t ω) := by
      rw [he]
      apply Finset.measurable_fun_sum
      intro W _
      exact Measurable.ite ((ha N) (measurableSet_singleton W)) (S.predictiveMultiplier_measurable _ _ _)
        measurable_const
    exact (hm.sub measurable_const).abs.aestronglyMeasurable
  let C := D.price 0 - D.orderCost 0 + |l|
  have hb : ∀ᶠ N in atTop, ∀ᵐ ω ∂D.P, ‖F N ω‖ ≤ C := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    filter_upwards [multiplier_bound S h3 N hN t] with ω hω
    rw [Real.norm_eq_abs,show F N ω = _ from rfl, abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hω (A N ω)) le_rfl)
  have hh : ∀ᵐ ω ∂D.P, Tendsto (fun N => F N ω) atTop (𝓝 0) := by
    filter_upwards [hp] with ω hω
    simpa only [sub_self,abs_zero] using (hω.sub (tendsto_const_nhds (x := l))).abs
  simpa using (tendsto_integral_filter_of_dominated_convergence (μ := D.P) (F := F)
    (f := fun _ => (0:ℝ)) (fun _ => C) (Eventually.of_forall hm) hb (integrable_const C) hh)

private lemma stock_limit (S : ScenarioTwoData D) (h1 : MeanFieldAssumptionOne S)
    (h3 : AssumptionThree S) (A6 : AssumptionSix D) (A7 : AssumptionSeven D)
    (t : Fin T) (A : (N : ℕ) → Omega → Assignment N T)
    (hp : ∀ᵐ ω ∂D.P, Tendsto (fun N => S.predictiveMultiplier N (A N ω) t ω)
      atTop (𝓝 (lambdaStar A6 A7 t))) (n : ℕ) :
    ∀ᵐ ω ∂D.P, Tendsto (fun N => (if hn : n < N then S.predictiveStock N (A N ω) ⟨n,hn⟩ t ω else 0) -
      limitStock S A6 A7 n t (if hn : n < N then (A N ω) ⟨n,hn⟩ t else false) ω) atTop (𝓝 0) := by
  filter_upwards [hp,finite_affine S h1 h3] with ω hh hs
  let c := 2 * D.range n t * (D.price n - D.orderCost n + D.holdingCost n)⁻¹
  have hlim := (tendsto_const_nhds (x := c)).mul
    ((tendsto_const_nhds (x := lambdaStar A6 A7 t)).sub hh)
  rw [sub_self,mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop n] with N hN
  rw [dif_pos hN,dif_pos hN,hs N (by omega)]
  dsimp [forecast,limitStock,c,finiteSystem,System.criticalRatio,System.margin,
    System.inverseTotalMargin,System.totalMargin]
  ring

end

theorem solution {T : ℕ} (hT : 0 < T) {Omega : Type u} [MeasurableSpace Omega]
    {D : MeanFieldPrimitives T Omega} (S : ScenarioTwoData D)
    (hScenario : ScenarioTwo S) (hA1 : MeanFieldAssumptionOne S)
    (hA3 : AssumptionThree S) (hA4 : AssumptionFour S) (hA5 : AssumptionFive D)
    (A6 : AssumptionSix D) (A7 : AssumptionSeven D) (hA8 : AssumptionEight A6 A7) :
    ∀ t,
      (∀ᵐ omega ∂D.P,
        Tendsto (fun N => randomMultiplier S N t omega) atTop (𝓝 (lambdaStar A6 A7 t))) ∧
      Tendsto (fun N => ∫ omega, |randomMultiplier S N t omega - lambdaStar A6 A7 t| ∂D.P)
        atTop (𝓝 0) ∧
      (∀ n, ∀ᵐ omega ∂D.P,
        Tendsto (fun N => randomStock S N n t omega -
          limitStock S A6 A7 n t
            (if hn : n < N then (S.assignment N omega) ⟨n, hn⟩ t else false) omega)
          atTop (𝓝 0)) ∧
      ∀ A : (N : ℕ) → Assignment N T,
        (∀ᵐ omega ∂D.P,
          Tendsto (fun N => deterministicMultiplier S A N t omega) atTop (𝓝 (lambdaStar A6 A7 t))) ∧
        Tendsto (fun N => ∫ omega,
          |deterministicMultiplier S A N t omega - lambdaStar A6 A7 t| ∂D.P) atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ omega ∂D.P,
          Tendsto (fun N => deterministicStock S A N n t omega -
            limitStock S A6 A7 n t (if hn : n < N then (A N) ⟨n, hn⟩ t else false) omega)
            atTop (𝓝 0) := by
  intro t
  have hind (N : ℕ) (W : Assignment N T) : IndepFun (S.assignment N) (noise S t W) D.P := by
    let f : ((Bool → ℕ → Fin T → ℝ) × (ℕ → Fin T → ℝ)) → ℝ :=
      fun v => ∑ i : Fin N, v.1 (W i t) i.val t
    have hm : Measurable f := by unfold f; fun_prop
    exact hA4.2.2.comp (measurable_pi_apply N) hm
  have hn := noise_tendsto S hScenario hA3 hA4 t S.assignment S.assignment_measurable hind
  have hp := price_limit S hA1 hA3 A6 A7 hA8 t S.assignment hn
  refine ⟨hp,l1_limit S hA3 t S.assignment S.assignment_measurable _ hp,
    stock_limit S hA1 hA3 A6 A7 t S.assignment hp, ?_⟩
  intro A
  let B (N : ℕ) (_ : Omega) := A N
  have hb (N : ℕ) : Measurable (B N) := measurable_const
  have hbi (N : ℕ) (W : Assignment N T) : IndepFun (B N) (noise S t W) D.P := by
    exact indepFun_const_left _ _
  have hbn := noise_tendsto S hScenario hA3 hA4 t B hb hbi
  have hbp := price_limit S hA1 hA3 A6 A7 hA8 t B hbn
  exact ⟨hbp, l1_limit S hA3 t B hb _ hbp, stock_limit S hA1 hA3 A6 A7 t B hbp⟩
