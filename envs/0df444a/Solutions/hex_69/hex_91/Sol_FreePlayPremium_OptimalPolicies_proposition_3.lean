-- Prove2me | solution 1 for FreePlayPremium.OptimalPolicies.proposition_3
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:02:54.805275+00:00
-- url     : https://prove2.me/submissions/281ad3a7-95de-4da7-9b13-1d95980cb9cd

import Definitions.hex_45.hex_e4.Def_FreePlayPremium_OptimalPolicies_Problem

open Set Filter MeasureTheory
open scoped Topology
open FreePlayPremium.OptimalPolicies

noncomputable def fppCexM : Problem :=
  { players := ⟨3, 1, 2⟩, horizon := 1, discount := 0, cost := fun x => 2 * x + x ^ 2 }

lemma fppCexM_valid : fppCexM.Valid := by
  refine ⟨⟨by norm_num [fppCexM], by norm_num [fppCexM], by norm_num [fppCexM],
    by norm_num [fppCexM]⟩, by norm_num [fppCexM], by norm_num [fppCexM],
    by norm_num [fppCexM], ?_⟩
  refine ⟨fun a => 2 + 2 * a, fun _ => 2, fun a ha => ⟨?_, ?_, ?_, by norm_num⟩⟩
  · have h1 : HasDerivAt (fun x : ℝ => 2 * x + x ^ 2) (2 + 2 * a) a :=
      (((hasDerivAt_id' a).const_mul (2:ℝ)).add (hasDerivAt_pow 2 a)).congr_deriv (by norm_num)
    exact h1.hasDerivWithinAt
  · have h1 : HasDerivAt (fun x : ℝ => 2 + 2 * x) 2 a :=
      (((hasDerivAt_id' a).const_mul (2:ℝ)).const_add 2).congr_deriv (by norm_num)
    exact h1.hasDerivWithinAt
  · simp at ha; linarith

lemma fppShare (p : ℝ) : premiumShare fppCexM.players p = if p ≤ 1 then 1 else 0 := by
  unfold premiumShare
  have : ¬ ((fppCexM.players.up : ℝ) < fppCexM.players.down) := by norm_num [fppCexM]
  rw [if_neg this]
  rfl

lemma fppDrift (n : ℝ) (u : ℝ × ℝ) (hu : u.2 ≤ 1) :
    fppCexM.system.drift n u = (u.1 + (3 - u.2) * n - 1) * (1 - n) := by
  show (u.1 + averageUtilityWithoutFriction fppCexM.players
    (premiumShare fppCexM.players u.2) u.2 * n - 1) * (1 - n) = _
  rw [fppShare, if_pos hu]
  simp [averageUtilityWithoutFriction, fppCexM]

lemma fppProfit (w : ControlPath)
    (hinc : IntegrableOn (fppCexM.incrementalCost w) (Icc 0 1))
    (hnn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ fppCexM.incrementalCost w t) :
    fppCexM.profit w = ((∫ t in Icc (0:ℝ) 1, fppCexM.discountedRevenue w t) -
      ∫ t in Icc (0:ℝ) 1, fppCexM.incrementalCost w t : ℝ) := by
  have h0 : fppCexM.cost 0 = 0 := by simp [fppCexM]
  have hH : fppCexM.horizon = 1 := rfl
  unfold Problem.profit
  rw [h0, hH]
  simp only [zero_mul, sub_zero]
  rw [← ofReal_integral_eq_lintegral_ofReal hinc
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hnn)),
    EReal.coe_ennreal_ofReal, max_eq_left (setIntegral_nonneg measurableSet_Icc hnn)]
  rfl

lemma fppRev (w : ControlPath) (x : ℝ) : fppCexM.discountedRevenue w x =
    w.state x * ((if w.price x ≤ 1 then 1 else 0) * w.price x) := by
  simp only [Problem.discountedRevenue, payment, fppShare]
  simp [fppCexM]

lemma fppInc (w : ControlPath) (x : ℝ) : fppCexM.incrementalCost w x =
    2 * w.advertising x + w.advertising x ^ 2 := by
  simp [Problem.incrementalCost, fppCexM]

lemma fppIncInt (w : ControlPath) (hm : AEMeasurable w.control (volume.restrict (Icc 0 1)))
    (B : ℝ) (hb : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ w.advertising x ∧ w.advertising x ≤ B) :
    IntegrableOn (fppCexM.incrementalCost w) (Icc 0 1) ∧
      ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ fppCexM.incrementalCost w x := by
  have hnn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ fppCexM.incrementalCost w x := by
    intro x hx; rw [fppInc]; have := hb x hx; nlinarith [this.1]
  refine ⟨?_, hnn⟩
  have heq : fppCexM.incrementalCost w = fun x => 2 * (w.control x).1 + (w.control x).1 ^ 2 := by
    funext x; rw [fppInc]; rfl
  have hmeas' : AEMeasurable (fppCexM.incrementalCost w) (volume.restrict (Icc 0 1)) := by
    rw [heq]; exact (hm.fst.const_mul 2).add (hm.fst.pow_const 2)
  refine Integrable.of_bound hmeas'.aestronglyMeasurable (2 * B + B ^ 2) ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn x hx), fppInc]
  have := hb x hx
  nlinarith

theorem solution : ¬ (∀ (M : Problem) (hM : M.Valid),
    ∃ q : ControlPath, M.GloballyOptimal q ∧
      StrictAntiOn q.advertising (Icc 0 M.horizon) ∧
      q.advertising M.horizon = 0 ∧
      Tendsto q.advertising (𝓝[>] 0) (𝓝 (q.advertising 0)) ∧
      Tendsto q.advertising (𝓝[<] M.horizon) (𝓝 0) ∧
      ∃ τ : ℝ, 0 ≤ τ ∧ τ < M.horizon ∧
        (∀ t ∈ Ico 0 τ, payment M.players (q.price t) = 0) ∧
        (∀ t ∈ Ioc τ M.horizon, 0 < payment M.players (q.price t)) ∧
        (M.players.up < M.players.down →
          q.price τ = M.players.down ∧
          Tendsto q.price (𝓝[>] τ) (𝓝 M.players.down) ∧
          StrictAntiOn q.price (Icc τ M.horizon) ∧
          q.price M.horizon = max (M.players.down / 2) M.players.up ∧
          Tendsto q.price (𝓝[<] M.horizon)
            (𝓝 (max (M.players.down / 2) M.players.up))) ∧
        (M.players.down < M.players.up →
          ∀ t ∈ Icc τ M.horizon, q.price t = M.players.down)) := by
  intro h
  obtain ⟨q, hopt, hanti, hT, -, hlim, τ, hτ0, hτ1, -, -, -, hdu⟩ := h fppCexM fppCexM_valid
  have hH : fppCexM.horizon = 1 := rfl
  rw [hH] at hanti hT hlim hτ1 hdu
  have hprice : ∀ t ∈ Icc τ 1, q.price t = 1 := hdu (by norm_num [fppCexM])
  obtain ⟨⟨⟨hmeas, hpt, hdint, hstate⟩, hrevint, hcostmeas⟩, hbest⟩ := hopt
  change AEMeasurable q.control (volume.restrict (Icc 0 1)) at hmeas
  change ∀ t ∈ Icc (0:ℝ) 1, q.control t ∈ fppCexM.system.controls ∧
    q.state t ∈ fppCexM.system.states at hpt
  change IntegrableOn (fun t => fppCexM.system.drift (q.state t) (q.control t)) (Icc 0 1) at hdint
  change ∀ t ∈ Icc (0:ℝ) 1, q.state t = 0 +
    ∫ s in Icc 0 t, fppCexM.system.drift (q.state s) (q.control s) at hstate
  change IntegrableOn (fppCexM.discountedRevenue q) (Icc 0 1) at hrevint
  change AEMeasurable (fppCexM.incrementalCost q) (volume.restrict (Icc 0 1)) at hcostmeas
  set f : ℝ → ℝ := fun t => fppCexM.system.drift (q.state t) (q.control t) with hf
  have hctrl : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ q.advertising t ∧ 0 ≤ q.price t := fun t ht =>
    (hpt t ht).1
  have hst : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ q.state t ∧ q.state t ≤ 1 := fun t ht => (hpt t ht).2
  -- state as primitive
  have hprim : EqOn q.state (fun t => ∫ x in (0:ℝ)..t, f x) (Icc 0 1) := by
    intro t ht
    rw [hstate t ht, zero_add, integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le ht.1).symm
  have hcont : ContinuousOn q.state (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
      (f := f) (by rw [uIcc_of_le zero_le_one]; exact hdint)
    rw [uIcc_of_le zero_le_one] at this
    exact this.congr hprim
  have hII : ∀ s t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → IntervalIntegrable f volume s t := by
    intro s t hs ht
    exact (hdint.mono_set (uIcc_subset_Icc hs ht)).intervalIntegrable
  -- some point with positive state
  obtain ⟨t0, ht0, hn0⟩ : ∃ t0 ∈ Ioo τ 1, 0 < q.state t0 := by
    by_contra hcon
    push Not at hcon
    have hz : ∀ t ∈ Ioo τ 1, q.state t = 0 := fun t ht =>
      le_antisymm (hcon t ht) (hst t ⟨by linarith [ht.1], ht.2.le⟩).1
    have hev : ∀ᶠ t in 𝓝[<] (1:ℝ), q.advertising t ∈ Iio 1 ∧ t ∈ Ioo τ 1 :=
      (hlim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))).and
        (Ioo_mem_nhdsLT hτ1 : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo τ 1)
    obtain ⟨u, hu1, hu2⟩ := hev.exists
    set t := (u + 1) / 2 with ht
    have hut : u < t := by rw [ht]; linarith [hu2.2]
    have htI : t ∈ Ioo τ 1 := ⟨by linarith [hu2.1], by rw [ht]; linarith [hu2.2]⟩
    have huI : u ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu2.1], hu2.2.le⟩
    have htI' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [htI.1], htI.2.le⟩
    have hdiff : q.state t - q.state u = ∫ x in u..t, f x := by
      rw [hprim htI', hprim huI]
      exact intervalIntegral.integral_interval_sub_left (hII 0 t ⟨le_refl _, zero_le_one⟩ htI')
        (hII 0 u ⟨le_refl _, zero_le_one⟩ huI)
    have hbound : ∫ x in u..t, f x ≤ ∫ x in u..t, (q.advertising u - 1) := by
      apply intervalIntegral.integral_mono_on hut.le (hII u t huI htI') intervalIntegrable_const
      intro x hx
      have hxI : x ∈ Ioo τ 1 := ⟨by linarith [hx.1, hu2.1], by linarith [hx.2, htI.2]⟩
      have hx0 := hz x hxI
      have hp : q.price x = 1 := hprice x ⟨hxI.1.le, hxI.2.le⟩
      have hfx : f x = q.advertising x - 1 := by
        simp only [hf]
        rw [fppDrift _ _ (le_of_eq hp), hx0]
        simp [ControlPath.advertising]
      rw [hfx]
      have : q.advertising x ≤ q.advertising u :=
        hanti.antitoneOn huI ⟨by linarith [hx.1, huI.1], by linarith [hx.2, htI.2]⟩ hx.1
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
    rw [hz t htI, hz u hu2] at hdiff
    have : q.advertising u - 1 < 0 := by have := hu1; simp at this; linarith
    nlinarith
  -- an interval of positive state
  have hca : ContinuousAt q.state t0 :=
    hcont.continuousAt (Icc_mem_nhds (by linarith [ht0.1]) ht0.2)
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 (hca.eventually (lt_mem_nhds (half_lt_self hn0)))
  set t2 := t0 + min (ε / 2) ((1 - t0) / 2) with ht2
  have hd1 : 0 < min (ε / 2) ((1 - t0) / 2) := lt_min (by linarith) (by linarith [ht0.2])
  have hd2 : min (ε / 2) ((1 - t0) / 2) ≤ ε / 2 := min_le_left _ _
  have hd3 : min (ε / 2) ((1 - t0) / 2) ≤ (1 - t0) / 2 := min_le_right _ _
  have ht02 : t0 < t2 := by linarith
  have ht21 : t2 < 1 := by linarith [ht0.2]
  set S := Icc t0 t2 with hS
  have hSsub : ∀ x ∈ S, x ∈ Icc (0:ℝ) 1 := fun x hx =>
    ⟨by linarith [hx.1, ht0.1], by linarith [hx.2]⟩
  have hSτ : ∀ x ∈ S, x ∈ Icc τ 1 := fun x hx =>
    ⟨by linarith [hx.1, ht0.1], by linarith [hx.2]⟩
  set η := q.state t0 / 2 with hη
  have hηpos : 0 < η := by linarith
  have hSn : ∀ x ∈ S, η < q.state x := by
    intro x hx
    apply hεb
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have ht2I : t2 ∈ Icc (0:ℝ) 1 := hSsub t2 ⟨ht02.le, le_rfl⟩
  have ha2 : 0 < q.advertising t2 := by
    have := hanti ht2I ⟨zero_le_one, le_rfl⟩ ht21
    rw [hT] at this; exact this
  set c := min (q.advertising t2) η with hc
  have hcpos : 0 < c := lt_min ha2 hηpos
  have hSa : ∀ x ∈ S, c ≤ q.advertising x := fun x hx =>
    (min_le_left _ _).trans (hanti.antitoneOn (hSsub x hx) ht2I hx.2)
  have hSc : ∀ x ∈ S, c < q.state x := fun x hx => (min_le_right _ _).trans_lt (hSn x hx)
  -- the improved policy
  obtain ⟨z, hzc, hzs⟩ : ∃ z : ControlPath, z.control =
      (fun x => q.control x - S.indicator (fun y => (c, c / q.state y)) x) ∧
      z.state = q.state := ⟨⟨_, _⟩, rfl, rfl⟩
  have hzin : ∀ x ∈ S, z.control x = ((q.control x).1 - c, (q.control x).2 - c / q.state x) := by
    intro x hx; rw [hzc]; simp [indicator_of_mem hx]; rfl
  have hzout : ∀ x ∉ S, z.control x = q.control x := by
    intro x hx; rw [hzc]; simp [indicator_of_notMem hx]
  have hqp : ∀ x ∈ S, (q.control x).2 = 1 := fun x hx => hprice x (hSτ x hx)
  have hdivle : ∀ x ∈ S, c / q.state x ≤ 1 := fun x hx =>
    (div_le_one (by linarith [hSc x hx])).2 (hSc x hx).le
  have hdivnn : ∀ x ∈ S, 0 ≤ c / q.state x := fun x hx =>
    div_nonneg hcpos.le (by linarith [hSc x hx])
  have hzdrift : ∀ x, fppCexM.system.drift (z.state x) (z.control x) = f x := by
    intro x
    rw [hzs]
    by_cases hx : x ∈ S
    · simp only [hf]
      have hp := hqp x hx
      have hn := hSc x hx
      rw [hzin x hx, fppDrift _ _ (by simp [hp]; exact hdivnn x hx),
        fppDrift _ _ (le_of_eq hp)]
      simp only [hp]
      have hn0' : q.state x ≠ 0 := by linarith
      field_simp
      ring
    · rw [hzout x hx]
  have hzmeas : AEMeasurable z.control (volume.restrict (Icc 0 1)) := by
    rw [hzc]
    exact hmeas.sub ((aemeasurable_const.prodMk
      ((hcont.aemeasurable measurableSet_Icc).const_div c)).indicator measurableSet_Icc)
  have hzadv : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ z.advertising x ∧ z.advertising x ≤ q.advertising 0 := by
    intro x hx
    have h0 : q.advertising x ≤ q.advertising 0 :=
      hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1
    by_cases hxS : x ∈ S
    · simp only [ControlPath.advertising, hzin x hxS]
      have := hSa x hxS
      simp only [ControlPath.advertising] at this h0
      constructor <;> linarith
    · simp only [ControlPath.advertising, hzout x hxS]
      exact ⟨(hctrl x hx).1, h0⟩
  have hqadv : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ q.advertising x ∧ q.advertising x ≤ q.advertising 0 :=
    fun x hx => ⟨(hctrl x hx).1, hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ hx hx.1⟩
  have hzrevEq : ∀ x, fppCexM.discountedRevenue z x =
      fppCexM.discountedRevenue q x - S.indicator (fun _ => c) x := by
    intro x
    rw [fppRev, fppRev, hzs]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      simp only [ControlPath.price, hzin x hx, hqp x hx]
      have h1 : 1 - c / q.state x ≤ 1 := by linarith [hdivnn x hx]
      have hn := hSc x hx
      rw [if_pos h1, if_pos le_rfl]
      have hn0' : q.state x ≠ 0 := by linarith
      field_simp
    · rw [indicator_of_notMem hx, sub_zero]
      simp only [ControlPath.price, hzout x hx]
      rfl
  have hzfeas : fppCexM.Feasible z := by
    refine ⟨⟨hzmeas, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      refine ⟨⟨(hzadv x hx).1, ?_⟩, by rw [hzs]; exact (hpt x hx).2⟩
      by_cases hxS : x ∈ S
      · rw [hzin x hxS, hqp x hxS]; simp only; linarith [hdivle x hxS]
      · rw [hzout x hxS]; exact (hctrl x hx).2
    · exact hdint.congr_fun (fun x _ => (hzdrift x).symm) measurableSet_Icc
    · intro t ht
      rw [hzs, hstate t ht]
      congr 1
      exact setIntegral_congr_fun measurableSet_Icc (fun x _ => by
        have := hzdrift x; rw [hzs] at this; exact this.symm)
    · exact (hrevint.sub ((continuous_const.integrableOn_Icc).indicator measurableSet_Icc)).congr_fun
        (fun x _ => (hzrevEq x).symm) measurableSet_Icc
    · have heq : fppCexM.incrementalCost z =
          fun x => 2 * (z.control x).1 + (z.control x).1 ^ 2 := by
        funext x; rw [fppInc]; rfl
      change AEMeasurable (fppCexM.incrementalCost z) (volume.restrict (Icc 0 1))
      rw [heq]; exact (hzmeas.fst.const_mul 2).add (hzmeas.fst.pow_const 2)
  have hzrevint : IntegrableOn (fppCexM.discountedRevenue z) (Icc 0 1) := hzfeas.2.1
  obtain ⟨hqi, hqnn⟩ := fppIncInt q hmeas _ hqadv
  obtain ⟨hzi, hznn⟩ := fppIncInt z hzmeas _ hzadv
  have hle := hbest z hzfeas
  rw [fppProfit q hqi hqnn, fppProfit z hzi hznn, EReal.coe_le_coe_iff,
    ← integral_sub hzrevint hzi, ← integral_sub hrevint hqi] at hle
  have hind : IntegrableOn (S.indicator fun _ => c) (Icc (0:ℝ) 1) :=
    (continuous_const.integrableOn_Icc).indicator measurableSet_Icc
  have hmono : ∫ x in Icc (0:ℝ) 1, ((fppCexM.discountedRevenue q x - fppCexM.incrementalCost q x)
      + S.indicator (fun _ => c) x) ≤
      ∫ x in Icc (0:ℝ) 1, (fppCexM.discountedRevenue z x - fppCexM.incrementalCost z x) := by
    refine setIntegral_mono_on ((hrevint.sub hqi).add hind) (hzrevint.sub hzi) measurableSet_Icc ?_
    intro x hx
    rw [hzrevEq x]
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, fppInc, fppInc]
      simp only [ControlPath.advertising, hzin x hxS]
      have := hSa x hxS
      simp only [ControlPath.advertising] at this
      nlinarith
    · rw [indicator_of_notMem hxS, fppInc, fppInc]
      simp only [ControlPath.advertising, hzout x hxS]
      linarith
  have hadd : ∫ x in Icc (0:ℝ) 1, ((fppCexM.discountedRevenue q x - fppCexM.incrementalCost q x)
      + S.indicator (fun _ => c) x) = (∫ x in Icc (0:ℝ) 1, (fppCexM.discountedRevenue q x -
      fppCexM.incrementalCost q x)) + ∫ x in Icc (0:ℝ) 1, S.indicator (fun _ => c) x :=
    integral_add (hrevint.sub hqi) hind
  rw [hadd, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.2 (fun x hx => hSsub x hx), setIntegral_const, Real.volume_real_Icc,
    smul_eq_mul] at hmono
  have : 0 < max (t2 - t0) 0 * c := mul_pos (lt_max_of_lt_left (by linarith)) hcpos
  linarith
