-- Prove2me | solution 1 for FinDisclosure.Threshold.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-18T14:21:54.912992+00:00
-- url     : https://prove2.me/submissions/9e790022-cc65-40e5-9325-5b09623307d1

import Definitions.hex_cc.hex_ba.Def_FinDisclosure_Threshold_Model

open MeasureTheory Set FinDisclosure.Threshold

private theorem finite_threshold_comp
    (F f0 m : ℝ → ℝ) (q t : ℝ) (hq : 0 < q) (ht : t ∈ Icc (0:ℝ) 1)
    (hFc : ContinuousOn F (Icc 0 1)) (hFm : MonotoneOn F (Icc 0 1))
    (hm : IntegrableOn m (Icc (0:ℝ) 1)) (hmt : IntegrableOn (thresholdDensity f0 q t) (Icc (0:ℝ) 1))
    (hm0 : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ m s ∧ q * m s ≤ f0 s)
    (ha : 0 ≤ F t) (hmass : ∫ s in (0:ℝ)..1, m s ≤ 1)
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
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,htmass] at h
  have hb := mul_le_mul_of_nonneg_left hmass ha
  change a * (∫ s in (0:ℝ)..1, m s) ≤ a * 1 at hb
  linarith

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


theorem solution (c f0 : ℝ → ℝ) (I B lam : ℝ) (hS : Standing c f0 I B lam)
    (hEc : ∫ s in (0:ℝ)..1, c s * f0 s < I) (hc1 : I < c 1) :
    ∃ qbar : ℝ, 0 < qbar ∧ qbar < 1 ∧
      (∀ q : ℝ, qbar < q → q ≤ 1 → ¬ ∃ m : ℝ → ℝ, Feas31 c f0 I q m) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∫ s in t..1, f0 s = qbar → ∫ s in t..1, (c s - I) * f0 s = 0 := by
  let J := Icc (0:ℝ) 1
  let g (s : ℝ) := (c s-I)*f0 s
  let U (t : ℝ) := ∫ s in t..1, g s
  let P (t : ℝ) := ∫ s in t..1, f0 s
  have h01 : (0:ℝ) ≤ 1 := by norm_num
  have hz : (0:ℝ) ∈ J := ⟨le_rfl,h01⟩
  have ho : (1:ℝ) ∈ J := ⟨h01,le_rfl⟩
  have hc0 : c 0 = 0 := le_antisymm (hS.c_range 0 hz).2 (hS.c_range 0 hz).1
  have hg : ContinuousOn g J := (hS.c_cont.sub continuousOn_const).mul hS.f0_cont
  have hi (F : ℝ → ℝ) (hF : ContinuousOn F J) (a b : ℝ) (ha : 0 ≤ a)
      (hb : b ≤ 1) (hab : a ≤ b) : IntervalIntegrable F volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (hF.integrableOn_Icc.mono_set (Icc_subset_Icc ha hb))
  have hsplit (F : ℝ → ℝ) (hF : ContinuousOn F J) {a b : ℝ}
      (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      (∫ s in a..b, F s) + (∫ s in b..1, F s) = ∫ s in a..1, F s :=
    intervalIntegral.integral_add_adjacent_intervals
      (hi F hF a b ha hb hab) (hi F hF b 1 (ha.trans hab) le_rfl hb)
  have htcont (F : ℝ → ℝ) (hF : ContinuousOn F J) :
      ContinuousOn (fun t => ∫ s in t..1, F s) J := by
    have hh : IntegrableOn F (uIcc (0:ℝ) 1) := by
      simpa only [uIcc_of_le h01] using hF.integrableOn_Icc
    simpa only [uIcc_of_le h01] using intervalIntegral.continuousOn_primitive_interval_left hh
  have hpst : StrictAntiOn P J := by
    intro a ha b hb hab
    have he := hsplit f0 hS.f0_cont ha.1 hab.le hb.2
    have hp := hS.f0_supp a b ha.1 hab hb.2
    change P b < P a
    dsimp [P]
    linarith
  have hP0 : P 0 = 1 := hS.f0_int
  have hP1 : P 1 = 0 := intervalIntegral.integral_same
  have hU0 : U 0 < 0 := by
    change (∫ s in (0:ℝ)..1, (c s-I)*f0 s) < 0
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub
      (hi (fun s => c s * f0 s) (hS.c_cont.mul hS.f0_cont) 0 1 le_rfl le_rfl h01)
      (hi f0 hS.f0_cont 0 1 le_rfl le_rfl h01 |>.const_mul I),
      intervalIntegral.integral_const_mul, hS.f0_int, mul_one]
    linarith
  let k := (I+c 1)/2
  have hk0 : I < k := by dsimp [k]; linarith
  have hk1 : k < c 1 := by dsimp [k]; linarith
  obtain ⟨u,hu,hcu⟩ := intermediate_value_Icc h01 hS.c_cont
    (show k ∈ Icc (c 0) (c 1) from ⟨by rw [hc0]; linarith [hS.I_pos],hk1.le⟩)
  have hu1 : u < 1 := lt_of_le_of_ne hu.2 (fun he => by rw [he] at hcu; linarith)
  have hUb (a : ℝ) (ha : a ∈ J) (hua : u ≤ a) (ha1 : a < 1) : 0 < U a := by
    have hm := intervalIntegral.integral_mono_on ha.2
      ((hi f0 hS.f0_cont a 1 ha.1 le_rfl ha.2).const_mul (k-I))
      (hi g hg a 1 ha.1 le_rfl ha.2) (fun s hs => by
        have hsJ : s ∈ J := ⟨ha.1.trans hs.1,hs.2⟩
        have hcs : k ≤ c s := by simpa only [hcu] using hS.c_mono hu hsJ (hua.trans hs.1)
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right hcs I) (hS.f0_nonneg s hsJ))
    rw [intervalIntegral.integral_const_mul] at hm
    exact (mul_pos (sub_pos.mpr hk0) (hS.f0_supp a 1 ha.1 ha1 le_rfl)).trans_le hm
  have hsubJ : Icc (0:ℝ) u ⊆ J := Icc_subset_Icc_right hu.2
  obtain ⟨r,hr,hUr⟩ := intermediate_value_Icc hu.1 ((htcont g hg).mono hsubJ)
     (show (0:ℝ) ∈ Icc (U 0) (U u) from ⟨hU0.le,(hUb u hu le_rfl hu1).le⟩)
  have hrJ := hsubJ hr
  change U r = 0 at hUr
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (fun he => by rw [← he] at hUr; exact (ne_of_lt hU0) hUr)
  have hr1 : r < 1 := hr.2.trans_lt hu1
  have hcr : c r < I := by
    by_contra! hh
    have hn : 0 ≤ ∫ s in r..u, g s := intervalIntegral.integral_nonneg hr.2 (μ := volume) (fun s hs => by
      have hsJ : s ∈ J := ⟨hr.1.trans hs.1,hs.2.trans hu.2⟩
      exact mul_nonneg (sub_nonneg.mpr (hh.trans (hS.c_mono hrJ hsJ hs.1))) (hS.f0_nonneg s hsJ))
    have he := hsplit g hg hr.1 hr.2 hu.2
    change (∫ s in r..u, g s) + U u = U r at he
    linarith [hUb u hu le_rfl hu1]
  refine ⟨P r, ?_, ?_, ?_, ?_⟩
  · simpa only [hP1] using hpst hrJ ho hr1
  · simpa only [hP0] using hpst hz hrJ hr0
  · intro q hqr hq1
    have hq0 : 0 < q := (by simpa only [hP1] using hpst hrJ ho hr1 : 0 < P r).trans hqr
    obtain ⟨t,ht,htq⟩ := intermediate_value_Icc' h01 (htcont f0 hS.f0_cont)
      (show q ∈ Icc (P 1) (P 0) from by rw [hP1,hP0]; exact ⟨hq0.le,hq1⟩)
    change (∫ s in t..1, f0 s) = q at htq
    have htr : t < r := by
      by_contra! hh
      have hw := hpst.antitoneOn hrJ ht hh
      change P t = q at htq
      linarith
    have hmU := intervalIntegral.integral_mono_on htr.le (hi g hg t r ht.1 hrJ.2 htr.le)
      ((hi f0 hS.f0_cont t r ht.1 hrJ.2 htr.le).const_mul (c r-I)) (fun s hs => by
        have hsJ : s ∈ J := ⟨ht.1.trans hs.1,hs.2.trans hrJ.2⟩
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right (hS.c_mono hsJ hrJ hs.2) I)
          (hS.f0_nonneg s hsJ))
    rw [intervalIntegral.integral_const_mul] at hmU
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hcr) (hS.f0_supp t r ht.1 htr hrJ.2)
    have he := hsplit g hg ht.1 htr.le hrJ.2
    change (∫ s in t..r, g s) + U r = U t at he
    have hUt : U t < 0 := by linarith
    rintro ⟨m,hm⟩
    let T := thresholdDensity f0 q t
    have hT : IntegrableOn T J := by
      change Integrable T (volume.restrict J)
      have hf : IntegrableOn (fun s => f0 s/q) J := (hS.f0_cont.div_const q).integrableOn_Icc
      have heq : T = (Ici t).indicator (fun s => f0 s/q) := by
        funext s
        by_cases hh : t ≤ s <;> simp [T,thresholdDensity,hh]
      rw [heq]
      exact hf.indicator (measurableSet_Ici (a:=t))
    have hTmass0 := interval_score_tail (fun _ => (1:ℝ)) f0 q t hq0 ht continuousOn_const hS.f0_cont
    simp only [one_mul,htq] at hTmass0
    have hTmass : (∫ s in (0:ℝ)..1, T s) = 1 := by
      change q * (∫ s in (0:ℝ)..1, T s) = q at hTmass0
      exact mul_left_cancel₀ hq0.ne' (hTmass0.trans (mul_one q).symm)
    have hccomp := finite_threshold_comp c f0 m q t hq0 ht hS.c_cont hS.c_mono
      hm.1 hT hm.2.1 (hS.c_range t ht).1 hm.2.2.1 hTmass
    have hcfin := interval_score_tail c f0 q t hq0 ht hS.c_cont hS.f0_cont
    have hce := mul_le_mul_of_nonneg_left (hm.2.2.2.trans hccomp) hq0.le
    have hdiff : U t = (∫ s in t..1, c s*f0 s) - I*q := by
      change (∫ s in t..1, (c s-I)*f0 s) = _
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub
        (hi (fun s => c s * f0 s) (hS.c_cont.mul hS.f0_cont) t 1 ht.1 le_rfl ht.2)
        ((hi f0 hS.f0_cont t 1 ht.1 le_rfl ht.2).const_mul I),
        intervalIntegral.integral_const_mul, htq]
    change q * I ≤ q * (∫ s in (0:ℝ)..1, c s*thresholdDensity f0 q t s) at hce
    linarith
  · intro t ht htq
    change P t = P r at htq
    have he : t = r := hpst.injOn ht hrJ htq
    subst t
    exact hUr

