-- Prove2me | solution 1 for FinDisclosure.Threshold.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T10:07:02.043718+00:00
-- url     : https://prove2.me/submissions/4e5f3f92-c108-460e-9754-7056d00bf4c4

import Definitions.hex_cc.hex_ba.Def_FinDisclosure_Threshold_Model

open MeasureTheory Set FinDisclosure.Threshold

private theorem finite_threshold_comp
    (F f0 m : ℝ → ℝ) (q t : ℝ) (hq : 0 < q) (ht : t ∈ Icc (0:ℝ) 1)
    (hFc : ContinuousOn F (Icc 0 1)) (hFm : MonotoneOn F (Icc 0 1))
    (hm : IntegrableOn m (Icc (0:ℝ) 1)) (hmt : IntegrableOn (thresholdDensity f0 q t) (Icc (0:ℝ) 1))
    (hm0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ m s ∧ q * m s ≤ f0 s)
    (hmass : ∫ s in (0:ℝ)..1, m s = 1)
    (htmass : ∫ s in (0:ℝ)..1, thresholdDensity f0 q t s = 1) :
    ∫ s in (0:ℝ)..1, F s * m s ≤ ∫ s in (0:ℝ)..1, F s * thresholdDensity f0 q t s := by
  let T := thresholdDensity f0 q t
  let a : ℝ := F t
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hmi := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2 hm
  have hti := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2 hmt
  have hFm₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2
    (hm.continuousOn_mul hFc isCompact_Icc)
  have hFt₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le h01).2
    (hmt.continuousOn_mul hFc isCompact_Icc)
  have hM : ∀ s ∈ Icc (0:ℝ) 1, F s * m s - a * m s ≤ F s * T s - a * T s := by
    intro s hs
    rw [← sub_mul,← sub_mul]
    by_cases ht' : t ≤ s
    · have hpos : 0 ≤ F s-a := sub_nonneg.mpr (hFm ht hs ht')
      have hb : m s ≤ T s := by
        change m s ≤ thresholdDensity f0 q t s
        rw [thresholdDensity,if_pos ht']
        exact (le_div_iff₀ hq).2 (by simpa only [mul_comm] using (hm0 s hs).2)
      exact mul_le_mul_of_nonneg_left hb hpos
    · have hneg : F s-a ≤ 0 := sub_nonpos.mpr (hFm hs ht (le_of_not_ge ht'))
      change (F s-a)*m s ≤ (F s-a)*thresholdDensity f0 q t s
      rw [thresholdDensity,if_neg ht',mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hneg (hm0 s hs).1
  have h := intervalIntegral.integral_mono_on h01
    (hFm₁.sub (hmi.const_mul a)) (hFt₁.sub (hti.const_mul a)) hM
  rw [intervalIntegral.integral_sub hFm₁ (hmi.const_mul a),
    intervalIntegral.integral_sub hFt₁ (hti.const_mul a),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,hmass,htmass] at h
  linarith

private theorem checked_prop7 (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam)
    (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (htq : ∫ s in t..1, f0 s = q) (hfeas : ∃ m : ℝ → ℝ, Feas30 c f0 I q m) :
    Feas30 c f0 I q (thresholdDensity f0 q t) ∧
      ∀ m : ℝ → ℝ, Feas30 c f0 I q m →
        obj c I B lam q m ≤ obj c I B lam q (thresholdDensity f0 q t) := by
  let J := Icc (0:ℝ) 1
  let T := thresholdDensity f0 q t
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hf : IntegrableOn (fun s => f0 s/q) J :=
    (hS.f0_cont.div_const q).integrableOn_Icc
  have hT : IntegrableOn T J := by
    change Integrable T (volume.restrict J)
    have hi := hf.indicator (measurableSet_Ici (a:=t))
    have he : T = (Ici t).indicator (fun s => f0 s/q) := by
      funext s
      by_cases hh : t ≤ s <;> simp [T,thresholdDensity,hh]
    rwa [he]
  have hTbounds (s : ℝ) (hs : s ∈ J) : 0 ≤ T s ∧ q*T s ≤ f0 s := by
    have hn := hS.f0_nonneg s hs
    by_cases hh : t ≤ s
    · change 0 ≤ thresholdDensity f0 q t s ∧ q*thresholdDensity f0 q t s ≤ f0 s
      rw [thresholdDensity,if_pos hh]
      refine ⟨div_nonneg hn hq0.le,?_⟩
      rw [mul_div_cancel₀ (f0 s) hq0.ne']
    · change 0 ≤ thresholdDensity f0 q t s ∧ q*thresholdDensity f0 q t s ≤ f0 s
      rw [thresholdDensity,if_neg hh,mul_zero]
      exact ⟨le_rfl,hn⟩
  have h0t : IntervalIntegrable T volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
      (hT.mono_set (Icc_subset_Icc_right ht.2))
  have ht1 : IntervalIntegrable T volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2
      (hT.mono_set (Icc_subset_Icc_left ht.1))
  have ht0 : (∫ s in (0:ℝ)..t, T s) = 0 := by
    trans ∫ s in (0:ℝ)..t, (0:ℝ)
    · apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      change thresholdDensity f0 q t s = 0
      rw [thresholdDensity,if_neg (not_le_of_gt hs.2)]
    · simp
  have h1t : (∫ s in t..1, T s) = 1 := by
    trans ∫ s in t..1, f0 s/q
    · apply intervalIntegral.integral_congr_Ioo_of_le ht.2
      intro s hs
      change thresholdDensity f0 q t s = _
      rw [thresholdDensity,if_pos hs.1.le]
    · simp only [div_eq_mul_inv,intervalIntegral.integral_mul_const,htq,mul_inv_cancel₀ hq0.ne']
  have hTmass : (∫ s in (0:ℝ)..1, T s) = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h0t ht1,ht0,h1t,zero_add]
  obtain ⟨m0,hm0⟩ := hfeas
  have hc := finite_threshold_comp c f0 m0 q t hq0 ht hS.c_cont hS.c_mono hm0.1 hT hm0.2.1 hm0.2.2.1 hTmass
  refine ⟨⟨hT,hTbounds,hTmass,hm0.2.2.2.trans hc⟩,?_⟩
  intro m hm
  have hgc : ContinuousOn (gE c I B lam) J := by
    unfold gE
    exact ((continuousOn_id.sub hS.c_cont).add continuousOn_const).add
      (continuousOn_const.mul (hS.c_cont.sub continuousOn_const))
  have hgm : MonotoneOn (gE c I B lam) J := by
    intro a ha b hb hab
    have h₁ := hS.resid_mono ha hb hab
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hS.c_mono ha hb hab) I) hS.lam_nonneg
    unfold gE
    linarith
  unfold obj
  exact mul_le_mul_of_nonneg_left
    (finite_threshold_comp (gE c I B lam) f0 m q t hq0 ht hgc hgm hm.1 hT hm.2.1 hm.2.2.1 hTmass)
    hq0.le

private theorem interval_score_tail (F f0 : ℝ → ℝ) (q t : ℝ) (hq : 0 < q)
    (ht : t ∈ Icc (0:ℝ) 1) (hF : ContinuousOn F (Icc 0 1)) (hf : ContinuousOn f0 (Icc 0 1)) :
    q * (∫ s in (0:ℝ)..1, F s * thresholdDensity f0 q t s) =
      ∫ s in t..1, F s * f0 s := by
  let H (s : ℝ) := F s * thresholdDensity f0 q t s
  have hfF : IntegrableOn (fun s => (F s * f0 s)/q) (Icc (0:ℝ) 1) :=
    ((hF.mul hf).div_const q).integrableOn_Icc
  have hH : IntegrableOn H (Icc (0:ℝ) 1) := by
    have he : H = (Ici t).indicator (fun s => (F s * f0 s)/q) := by
      funext s
      by_cases hs : t ≤ s <;> simp [H,thresholdDensity,hs,mul_div_assoc]
    exact he ▸ hfF.indicator (measurableSet_Ici (a:=t))
  have h0t : IntervalIntegrable H volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hH.mono_set (Icc_subset_Icc_right ht.2))
  have ht1 : IntervalIntegrable H volume t 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).2 (hH.mono_set (Icc_subset_Icc_left ht.1))
  have hzero : (∫ s in (0:ℝ)..t, H s) = 0 := by
    trans ∫ s in (0:ℝ)..t, (0:ℝ)
    · apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      simp [H,thresholdDensity,not_le_of_gt hs.2]
    · simp
  have htail : (∫ s in t..1, H s) = ∫ s in t..1, (F s*f0 s)/q := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.2
    intro s hs
    simp [H,thresholdDensity,hs.1.le,mul_div_assoc]
  change q*(∫ s in (0:ℝ)..1, H s) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals h0t ht1,hzero,zero_add,htail]
  simp only [div_eq_mul_inv,intervalIntegral.integral_mul_const]
  field_simp

theorem solution (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam) (hB : lam * I ≤ B)
    (q q' : ℝ) (hq0 : 0 < q) (hqq' : q < q') (hq'1 : q' < 1)
    (hfeas : ∃ m : ℝ → ℝ, Feas30 c f0 I q' m) :
    V c f0 I B lam q < V c f0 I B lam q' := by
  let J := Icc (0:ℝ) 1
  let F := gE c I B lam
  let tail (t : ℝ) := ∫ s in t..1, f0 s
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hfi : IntegrableOn f0 J := hS.f0_cont.integrableOn_Icc
  have htc : ContinuousOn tail J := by
    have hh : IntegrableOn f0 (uIcc (0:ℝ) 1) := by simpa only [uIcc_of_le h01] using hfi
    simpa only [uIcc_of_le h01] using intervalIntegral.continuousOn_primitive_interval_left hh
  have ht0 : tail 0 = 1 := hS.f0_int
  have ht1 : tail 1 = 0 := intervalIntegral.integral_same
  have hcut (v : ℝ) (hv : v ∈ J) : ∃ r ∈ J, tail r = v := by
    have hh : v ∈ Icc (tail 1) (tail 0) := by simpa only [ht1,ht0] using hv
    exact intermediate_value_Icc' h01 htc hh
  have hq1 : q < 1 := hqq'.trans hq'1
  have hq'0 := hq0.trans hqq'
  obtain ⟨t,ht,htq⟩ := hcut q ⟨hq0.le,hq1.le⟩
  obtain ⟨t',ht',htq'⟩ := hcut q' ⟨hq'0.le,hq'1.le⟩
  have htc' : t' < t := by
    by_contra! hn
    have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le hn).2 (hfi.mono_set
      (Icc_subset_Icc ht.1 ht'.2))
    have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le ht'.2).2 (hfi.mono_set
      (Icc_subset_Icc_left ht'.1))
    have he := intervalIntegral.integral_add_adjacent_intervals hl hr
    have hg := intervalIntegral.integral_nonneg (μ := volume) hn (fun s hs =>
      hS.f0_nonneg s (Icc_subset_Icc ht.1 ht'.2 hs))
    change (∫ s in t..t', f0 s) + tail t' = tail t at he
    rw [htq,htq'] at he
    linarith
  have hFc : ContinuousOn F J := by
    unfold F gE
    exact ((continuousOn_id.sub hS.c_cont).add continuousOn_const).add
      (continuousOn_const.mul (hS.c_cont.sub continuousOn_const))
  have hFm : MonotoneOn F J := by
    intro x hx y hy hxy
    have hr := hS.resid_mono hx hy hxy
    have hc := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hS.c_mono hx hy hxy) I) hS.lam_nonneg
    unfold F gE
    linarith
  have hnonneg (s : ℝ) (hs : s ∈ J) : 0 ≤ F s := by
    have hc := hS.c_range s hs
    have hh := mul_nonneg hS.lam_nonneg hc.1
    unfold F gE
    linarith
  have hpos (s : ℝ) (hs : s ∈ J) (hs0 : 0 < s) : 0 < F s := by
    have hc := hS.c_range s hs
    unfold F gE
    by_cases hl : lam=0
    · rw [hl,zero_mul,add_zero]
      linarith [hS.B_pos]
    · have hp : 0 < lam := lt_of_le_of_ne hS.lam_nonneg (Ne.symm hl)
      have hh := mul_nonneg (sub_nonneg.mpr hS.lam_le_one) (sub_nonneg.mpr hc.2)
      nlinarith [mul_pos hp hs0]
  let U (t : ℝ) := ∫ s in t..1, F s * f0 s
  have hU0 : 0 ≤ U t :=
    intervalIntegral.integral_nonneg ht.2 (fun s hs => mul_nonneg
      (hnonneg s (Icc_subset_Icc_left ht.1 hs)) (hS.f0_nonneg s (Icc_subset_Icc_left ht.1 hs)))
  have hUt : U t < U t' := by
    let u := (t'+t)/2
    have hlu : t' ≤ u := by dsimp [u]; linarith
    have hut : u < t := by dsimp [u]; linarith
    have hu : u ∈ J := ⟨ht'.1.trans hlu,hut.le.trans ht.2⟩
    have hu0 : 0 < u := by dsimp [u]; linarith [ht'.1]
    have hFu := hpos u hu hu0
    have hFi : IntegrableOn (fun s => F s*f0 s) J volume := (hFc.mul hS.f0_cont).integrableOn_Icc
    have hI (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
        IntervalIntegrable (fun s => F s*f0 s) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
        (hFi.mono_set (Icc_subset_Icc ha hb))
    have hfut : IntervalIntegrable f0 volume u t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hut.le).2 (hfi.mono_set (Icc_subset_Icc hu.1 ht.2))
    have hi := intervalIntegral.integral_mono_on hut.le
      (hfut.const_mul (F u))
      (hI u t hu.1 ht.2 hut.le)
      (fun s hs => mul_le_mul_of_nonneg_right
        (hFm hu (Icc_subset_Icc hu.1 ht.2 hs) hs.1)
        (hS.f0_nonneg s (Icc_subset_Icc hu.1 ht.2 hs)))
    rw [intervalIntegral.integral_const_mul] at hi
    have hin := (mul_pos hFu (hS.f0_supp u t hu.1 hut ht.2)).trans_le hi
    have hr := intervalIntegral.integral_nonneg (μ := volume) hlu (fun s hs =>
      mul_nonneg (hnonneg s (Icc_subset_Icc ht'.1 hu.2 hs))
        (hS.f0_nonneg s (Icc_subset_Icc ht'.1 hu.2 hs)))
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hI t' u ht'.1 hu.2 hlu) (hI u t hu.1 ht.2 hut.le)
    have hsum' := intervalIntegral.integral_add_adjacent_intervals
      (hI t' t ht'.1 ht.2 htc'.le) (hI t 1 ht.1 le_rfl ht.2)
    change _ + U t = U t' at hsum'
    linarith
  have hbound (v r : ℝ) (hv : 0 < v) (hr : r ∈ J) (hrv : tail r = v) :
      ∀ m, Feas30 c f0 I v m → obj c I B lam v m ≤ U r := by
    intro m hm
    let T := thresholdDensity f0 v r
    have hfi' : IntegrableOn (fun s => f0 s/v) J := (hS.f0_cont.div_const v).integrableOn_Icc
    have hT : IntegrableOn T J := by
      have he : T = (Ici r).indicator (fun s => f0 s/v) := by
        funext s
        by_cases hh : r ≤ s <;> simp [T,thresholdDensity,hh]
      rw [he]
      exact hfi'.indicator measurableSet_Ici
    have hmass := interval_score_tail (fun _ => 1) f0 v r hv hr continuousOn_const hS.f0_cont
    simp only [one_mul] at hmass
    change v*(∫ s in (0:ℝ)..1, T s)=tail r at hmass
    rw [hrv] at hmass
    have hm' : (∫ s in (0:ℝ)..1, T s) = 1 := by
      apply (mul_right_inj' hv.ne').1
      simpa only [mul_one] using hmass
    have hc := finite_threshold_comp F f0 m v r hv hr hFc hFm hm.1 hT hm.2.1 hm.2.2.1 hm'
    have he := interval_score_tail F f0 v r hv hr hFc hS.f0_cont
    change v*(∫ s in (0:ℝ)..1, F s*T s) = U r at he
    exact (mul_le_mul_of_nonneg_left hc hv.le).trans_eq he
  have hupper : V c f0 I B lam q ≤ U t := by
    let S := obj c I B lam q '' {m | Feas30 c f0 I q m}
    by_cases hn : S.Nonempty
    · exact csSup_le hn (fun x hx => by
        obtain ⟨m,hm,rfl⟩ := hx
        exact hbound q t hq0 ht htq m hm)
    · change sSup S ≤ _
      rw [not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
      exact hU0
  have hlower : U t' ≤ V c f0 I B lam q' := by
    have hfeasT := (checked_prop7 c f0 I B lam hS q' hq'0 hq'1 t' ht' htq' hfeas).1
    have hobj : obj c I B lam q' (thresholdDensity f0 q' t') = U t' :=
      interval_score_tail F f0 q' t' hq'0 ht' hFc hS.f0_cont
    rw [← hobj]
    exact le_csSup ⟨U t',fun x hx => by
      obtain ⟨m,hm,rfl⟩ := hx
      exact hbound q' t' hq'0 ht' htq' m hm⟩ ⟨thresholdDensity f0 q' t',hfeasT,rfl⟩
  exact hupper.trans_lt (hUt.trans_le hlower)
