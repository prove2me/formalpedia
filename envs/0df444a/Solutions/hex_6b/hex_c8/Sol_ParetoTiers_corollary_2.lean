-- Prove2me | solution 1 for ParetoTiers.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:00:42.890484+00:00
-- url     : https://prove2.me/submissions/4cc6a004-c679-4b9a-a2c5-a7c9cc0aff6a

import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
open MeasureTheory Set ParetoTiers intervalIntegral
private lemma triple_quant {F : Measure ℝ} (hd : IsDist01 F) {L q H p v : ℝ}
    (hl : L < q) (hh : q < H) (hp : 0 < p) (hv : 0 < v) (hs : p+v < 1)
    (he : F = ENNReal.ofReal p • Measure.dirac L + ENNReal.ofReal (1-p-v) • Measure.dirac q +
      ENNReal.ofReal v • Measure.dirac H) :
    (∀ u ∈ Ioc (0:ℝ) p, quantile F u = L) ∧
    (∀ u ∈ Ioc p (1-v), quantile F u = q) ∧
    (∀ u ∈ Ioc (1-v) 1, quantile F u = H) := by
  classical
  have hm : 0 < 1-p-v := by linarith
  have bounds (a t : ℝ) (ht : 0 < t) (h : ENNReal.ofReal t • Measure.dirac a ≤ F) : a ∈ Icc (0:ℝ) 1 := by
    by_contra hn
    have h' := h (Icc (0:ℝ) 1)ᶜ
    rw [hd.2,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_compl hn)] at h'
    simpa [ht.not_ge] using h'
  have hL : L ∈ Icc (0:ℝ) 1 := bounds L p hp (by rw [he]; intro s; simp only [Measure.add_apply]; exact le_trans (le_add_right le_rfl) (le_add_right le_rfl))
  have hH : H ∈ Icc (0:ℝ) 1 := bounds H v hv (by rw [he]; intro s; simp only [Measure.add_apply]; exact le_add_left le_rfl)
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨hL.1.trans hl.le,hh.le.trans hH.2⟩
  have hc (z : ℝ) : cdf F z = (if L ≤ z then p else 0) + (if q ≤ z then 1-p-v else 0) + (if H ≤ z then v else 0) := by
    rw [cdf,he]
    simp only [measureReal_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h₁ : L ≤ z <;> by_cases h₂ : q ≤ z <;> by_cases h₃ : H ≤ z <;> simp [Set.indicator, mem_Iic, h₁,h₂,h₃, ENNReal.toReal_add, ENNReal.toReal_ofReal, hp.le,hv.le,hm.le]
  have cL : cdf F L = p := by simp [hc,hl.not_ge,(hl.trans hh).not_ge]
  have cq : cdf F q = 1-v := by simp [hc,hl.le,hh.not_ge]; ring
  have cH : cdf F H = 1 := by simp [hc,hh.le,(hl.trans hh).le]; ring
  have inv (u a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (h : u ≤ cdf F a) (h' : ∀ z < a, cdf F z < u) :
      quantile F u = a := by
    apply IsLeast.csInf_eq
    refine ⟨Or.inr ⟨ha,h⟩,?_⟩
    rintro z (rfl | ⟨_,hz⟩)
    · exact ha.2
    · exact le_of_not_gt (fun hza => (h' _ hza).not_ge hz)
  refine ⟨?_,?_,?_⟩
  · intro u hu
    apply inv _ _ hL (cL ▸ hu.2)
    intro z hz
    simp [hc,hz.not_ge,(hz.trans hl).not_ge,((hz.trans hl).trans hh).not_ge,hu.1]
  · intro u hu
    apply inv _ _ hq (cq ▸ hu.2)
    intro z hz
    simp only [hc,if_neg hz.not_ge,if_neg (hz.trans hh).not_ge,add_zero]
    split_ifs <;> linarith [hu.1]
  · intro u hu
    apply inv _ _ hH (cH ▸ hu.2)
    intro z hz
    simp only [hc,if_neg hz.not_ge,add_zero]
    split_ifs <;> linarith [hu.1]

private noncomputable def jump (a x : ℝ) : ℝ := if a < x then 1 else 0
private lemma jumpMono (a : ℝ) : Monotone (jump a) := by
  intro x y h
  dsimp [jump]; split_ifs <;> grind
private lemma jumpInt {l a x : ℝ} (hla : l ≤ a) (hlx : l ≤ x) :
    (∫ s in l..x, jump a s) = max (x-a) 0 := by
  have low (y : ℝ) (hy : y ≤ a) (hly : l ≤ y) : (∫ s in l..y, jump a s) = 0 := by
    calc
      _ = ∫ _ in l..y, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu; rw [uIcc_of_le hly] at hu; simp [jump,not_lt.mpr (hu.2.trans hy)]
      _ = _ := by simp
  rcases le_total x a with h|h
  · rw [low x h hlx,max_eq_right (sub_nonpos.mpr h)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals ((jumpMono a).intervalIntegrable (a := l) (b := a)) ((jumpMono a).intervalIntegrable (b := x)), low a le_rfl hla,zero_add,max_eq_left (sub_nonneg.mpr h)]
    calc
      _ = ∫ _ in a..x, (1:ℝ) := by
        apply intervalIntegral.integral_congr_ae
        apply Filter.Eventually.of_forall
        intro u hu; rw [uIoc_of_le h] at hu; simp [jump,hu.1]
      _ = _ := by simp
private lemma jumpWeighted (T : TypeDist) {a : ℝ} (ha : a ∈ Icc T.lo T.hi) :
    (∫ x in T.lo..T.hi, jump a x * T.g x) = 1 - T.G a := by
  have hg (l r : ℝ) (hl : l ∈ Icc T.lo T.hi) (hr : r ∈ Icc T.lo T.hi) :
      IntervalIntegrable T.g volume l r := (T.g_cont.mono (uIcc_subset_Icc hl hr)).intervalIntegrable
  have i₁ := hg _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ ha
  have i₂ := hg _ _ ha ⟨T.lo_lt_hi.le,le_rfl⟩
  have j (l r : ℝ) (hl : l ∈ Icc T.lo T.hi) (hr : r ∈ Icc T.lo T.hi) :
      IntervalIntegrable (fun x => jump a x * T.g x) volume l r :=
    (jumpMono a).intervalIntegrable.mul_continuousOn (T.g_cont.mono (uIcc_subset_Icc hl hr))
  rw [← intervalIntegral.integral_add_adjacent_intervals (j _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ ha) (j _ _ ha ⟨T.lo_lt_hi.le,le_rfl⟩)]
  have lo : (∫ x in T.lo..a, jump a x * T.g x) = ∫ _ in T.lo..a,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le ha.1] at hx; simp [jump,not_lt.mpr hx.2]
  have hi : (∫ x in a..T.hi, jump a x * T.g x) = ∫ x in a..T.hi,T.g x := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x hx; rw [uIoc_of_le ha.2] at hx; simp [jump,hx.1]
  rw [lo,hi]
  have he := intervalIntegral.integral_add_adjacent_intervals i₁ i₂
  rw [T.g_integral] at he
  simp [TypeDist.G,min_eq_left ha.2,max_eq_right ha.1]; linarith

private lemma stepUtility (T : TypeDist) (F : Measure ℝ) (L A B a b : ℝ)
    (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi)
    (hq : ∀ x ∈ Ioc T.lo T.hi, alloc T F x = L + A*jump a x + B*jump b x)
    (r : ℝ) (hr : r ∈ Icc T.lo T.hi) :
    utility T F r = L*r + A*(a*(1-T.G a) + max (r-a) 0) + B*(b*(1-T.G b) + max (r-b) 0) := by
  have int (x : ℝ) (hx : x ∈ Icc T.lo T.hi) :
      (∫ s in T.lo..x,alloc T F s) = (x-T.lo)*L + A*max (x-a) 0 + B*max (x-b) 0 := by
    have ia : IntervalIntegrable (jump a) volume T.lo x := (jumpMono a).intervalIntegrable
    have ib : IntervalIntegrable (jump b) volume T.lo x := (jumpMono b).intervalIntegrable
    calc
      _ = ∫ s in T.lo..x, L+A*jump a s+B*jump b s := by
        apply intervalIntegral.integral_congr_ae
        apply Filter.Eventually.of_forall
        intro s hs; rw [uIoc_of_le hx.1] at hs; exact hq s ⟨hs.1,hs.2.trans hx.2⟩
      _ = _ := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add (ia.const_mul A)) (ib.const_mul B),
          intervalIntegral.integral_add intervalIntegrable_const (ia.const_mul A),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          jumpInt ha.1 hx.1,jumpInt hb.1 hx.1,intervalIntegral.integral_const,smul_eq_mul]
  have hj (x t : ℝ) : x * jump t x - max (x-t) 0 = t * jump t x := by
    by_cases h : t < x
    · simp [jump,h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [jump,h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  have hg : IntervalIntegrable T.g volume T.lo T.hi := (T.g_cont.mono (uIcc_subset_Icc ⟨le_rfl,T.lo_lt_hi.le⟩ ⟨T.lo_lt_hi.le,le_rfl⟩)).intervalIntegrable
  have jg (t : ℝ) : IntervalIntegrable (fun x => jump t x * T.g x) volume T.lo T.hi :=
    (jumpMono t).intervalIntegrable.mul_continuousOn (by simpa [uIcc_of_le T.lo_lt_hi.le] using T.g_cont)
  have hc : utilityConst T F = (T.lo*L) + (A*a)*(1-T.G a) + (B*b)*(1-T.G b) := by
    calc
      _ = ∫ x in T.lo..T.hi, (T.lo*L)*T.g x + (A*a)*(jump a x*T.g x) + (B*b)*(jump b x*T.g x) := by
        apply intervalIntegral.integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x hx; rw [uIoc_of_le T.lo_lt_hi.le] at hx
        rw [hq x hx,int x ⟨hx.1.le,hx.2⟩]
        linear_combination A*T.g x*(hj x a) + B*T.g x*(hj x b)
      _ = _ := by
        rw [intervalIntegral.integral_add ((hg.const_mul _).add ((jg a).const_mul _)) ((jg b).const_mul _),
          intervalIntegral.integral_add (hg.const_mul _) ((jg a).const_mul _)]
        simp only [intervalIntegral.integral_const_mul,T.g_integral,mul_one,jumpWeighted T ha,jumpWeighted T hb]
  rw [utility,hc,int r hr]
  ring

private lemma gcdf (T : TypeDist) {x : ℝ} (hx : x ∈ Icc T.lo T.hi) :
    T.G x = ∫ s in T.lo..x, T.g s := by simp [TypeDist.G,min_eq_left hx.2,max_eq_right hx.1]

private lemma strictG (T : TypeDist) : StrictMonoOn T.G (Icc T.lo T.hi) := by
  intro x hx y hy hxy
  have hg (a b : ℝ) (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi) :
      IntervalIntegrable T.g volume a b := (T.g_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [gcdf T hx,gcdf T hy, ← intervalIntegral.integral_add_adjacent_intervals (hg _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ hx) (hg _ _ hx hy)]
  exact lt_add_of_pos_right _ (intervalIntegral_pos_of_pos_on (hg _ _ hx hy)
    (fun z hz => T.g_pos z ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩) hxy)

private lemma cutoff (T : TypeDist) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ t ∈ Ioo T.lo T.hi, T.G t = p := by
  have h₀ : T.G T.lo = 0 := by simp [TypeDist.G,min_eq_left T.lo_lt_hi.le]
  have h₁ : T.G T.hi = 1 := by simp [TypeDist.G,max_eq_right T.lo_lt_hi.le,T.g_integral]
  have hc : ContinuousOn T.G (Icc T.lo T.hi) := by
    apply ContinuousOn.congr _ (fun x hx => gcdf T hx)
    have hh := continuousOn_primitive_interval (μ := volume) (a := T.lo) (b := T.hi)
      (f := T.g) (by rw [uIcc_of_le T.lo_lt_hi.le]; exact T.g_cont.integrableOn_Icc)
    simpa [uIcc_of_le T.lo_lt_hi.le] using hh
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc T.lo_lt_hi.le hc (show p ∈ Icc (T.G T.lo) (T.G T.hi) by simpa [h₀,h₁] using Ioo_subset_Icc_self hp)
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by intro e; rw [← e,h₀] at he; linarith [hp.1]),
    lt_of_le_of_ne ht.2 (by intro e; rw [e,h₁] at he; linarith [hp.2])⟩,he⟩

private lemma inverse_at (T : TypeDist) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    T.Ginv p ∈ Ioo T.lo T.hi ∧ T.G (T.Ginv p) = p := by
  obtain ⟨t,ht,he⟩ := cutoff T hp
  have h : T.Ginv p = t := by
    apply IsLeast.csInf_eq
    refine ⟨⟨Ioo_subset_Icc_self ht,he.ge⟩,?_⟩
    intro x hx
    by_contra! hh
    exact (not_lt_of_ge (he ▸ hx.2)) (strictG T hx.1 (Ioo_subset_Icc_self ht) hh)
  simpa [h] using And.intro ht he


theorem solution (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (F : Measure ℝ) (hF : F ∈ 𝓕) (QL QH πL πH : ℝ)
    (hQL : QL < equityQ 𝓕) (hQH : equityQ 𝓕 < QH) (hπL : 0 < πL) (hπH : 0 < πH)
    (hπ : πL + πH < 1)
    (hFeq : F = ENNReal.ofReal πL • Measure.dirac QL
      + ENNReal.ofReal (1 - πL - πH) • Measure.dirac (equityQ 𝓕)
      + ENNReal.ofReal πH • Measure.dirac QH) :
    IsStrictParetoImprovement T 𝓕 F ↔
      πL / πH * (T.Ginv πL / T.Ginv (1 - πH)) < (QH - equityQ 𝓕) / (equityQ 𝓕 - QL) := by
  let q := equityQ 𝓕
  let a := T.Ginv πL
  let b := T.Ginv (1-πH)
  obtain ⟨ha,hea⟩ : a ∈ Ioo T.lo T.hi ∧ T.G a = πL := inverse_at T ⟨hπL,by linarith⟩
  obtain ⟨hb,heb⟩ : b ∈ Ioo T.lo T.hi ∧ T.G b = 1-πH := inverse_at T ⟨by linarith,by linarith⟩
  have hab : a < b := by
    by_contra! hn
    have h := T.G_mono hn
    rw [hea,heb] at h
    linarith
  have hapos := T.lo_nonneg.trans_lt ha.1
  have hbpos := hapos.trans hab
  have h₀ : T.G T.lo = 0 := by simp [TypeDist.G,min_eq_left T.lo_lt_hi.le]
  have h₁ : T.G T.hi = 1 := by simp [TypeDist.G,max_eq_right T.lo_lt_hi.le,T.g_integral]
  let A := q-QL
  let B := QH-q
  have hA : 0 < A := sub_pos.mpr hQL
  have hB : 0 < B := sub_pos.mpr hQH
  have ha' := Ioo_subset_Icc_self ha
  have hb' := Ioo_subset_Icc_self hb
  obtain ⟨hL,hM,hH⟩ := triple_quant (h𝓕.1 F hF) hQL hQH hπL hπH hπ hFeq
  have hstep (x : ℝ) (hx : x ∈ Ioc T.lo T.hi) :
      alloc T F x = QL + A*jump a x + B*jump b x := by
    have hx' : x ∈ Icc T.lo T.hi := ⟨hx.1.le,hx.2⟩
    by_cases hax : a < x
    · by_cases hbx : b < x
      · have hhi := hH (T.G x) ⟨heb ▸ strictG T hb' hx' hbx, h₁ ▸ T.G_mono hx.2⟩
        change quantile F (T.G x) = _
        rw [hhi]; simp [jump,hax,hbx,A,B]
      · have hmid := hM (T.G x) ⟨hea ▸ strictG T ha' hx' hax,heb ▸ T.G_mono (le_of_not_gt hbx)⟩
        change quantile F (T.G x) = _
        rw [hmid]; simp [jump,hax,hbx,A,q]
    · have hlo := hL (T.G x) ⟨h₀ ▸ strictG T ⟨le_rfl,T.lo_lt_hi.le⟩ hx' hx.1,hea ▸ T.G_mono (le_of_not_gt hax)⟩
      change quantile F (T.G x) = _
      rw [hlo]; simp [jump,hax,not_lt.mpr ((le_of_not_gt hax).trans hab.le)]
  let S := B*b*πH-A*a*πL
  have hu (r : ℝ) (hr : r ∈ Icc T.lo T.hi) :
      utility T F r - r*q = S + A*(max (r-a) 0 - (r-a)) + B*max (r-b) 0 := by
    rw [stepUtility T F QL A B a b ha' hb' hstep r hr,hea,heb]
    dsimp [S,A,B]; ring
  have he : IsStrictParetoImprovement T 𝓕 F ↔ 0 < S := by
    constructor
    · rintro ⟨_,hs⟩
      have h := hs a ha'
      change a*q < _ at h
      have hv := hu a ha'
      simp [max_eq_right (sub_nonpos.mpr hab.le)] at hv
      linarith
    · intro hs
      refine ⟨hF,fun r hr => ?_⟩
      change r*q < _
      linarith [hu r hr, mul_nonneg hA.le (sub_nonneg.mpr (le_max_left (r-a) 0)),mul_nonneg hB.le (le_max_right (r-b) 0)]
  rw [he]
  change 0 < B*b*πH-A*a*πL ↔ πL/πH*(a/b) < B/A
  rw [div_mul_div_comm,div_lt_div_iff₀ (mul_pos hπH hbpos) hA]
  constructor <;> intro h <;> linarith
