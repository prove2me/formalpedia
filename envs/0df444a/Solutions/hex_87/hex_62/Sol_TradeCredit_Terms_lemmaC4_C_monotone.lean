-- Prove2me | solution 1 for TradeCredit.Terms.lemmaC4_C_monotone
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T12:17:07.208625+00:00
-- url     : https://prove2.me/submissions/c29e2b70-23a3-4242-b33f-c21f16d573b7

import Mathlib
import Definitions.hex_f1.hex_09.Def_TradeCredit_Terms_Model
namespace TradeCredit.Terms

end TradeCredit.Terms

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_ii {g : ℝ → ℝ} (hc : ContinuousOn g (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply hc.mono
  intro x hx
  rcases Set.mem_uIcc.1 hx with h | h
  · exact le_trans ha h.1
  · exact le_trans hb h.1

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_Fcont (f : ℝ → ℝ) (hf : DemandModel f) : ContinuousOn (F f) (Ici 0) := by
  intro x hx
  have hx' : (0:ℝ) ≤ x := hx
  have hint : IntegrableOn f (uIcc 0 (x+1)) volume := by
    apply (hf.continuousOn.mono _).integrableOn_compact isCompact_uIcc
    intro y hy
    rcases Set.mem_uIcc.1 hy with h | h
    · exact h.1
    · exact le_trans (by linarith) h.1
  have h := intervalIntegral.continuousOn_primitive_interval hint
  have h2 : ContinuousWithinAt (fun y => ∫ t in (0:ℝ)..y, f t) (uIcc 0 (x+1)) x :=
    h x (Set.mem_uIcc.2 (Or.inl ⟨hx', by linarith⟩))
  apply h2.mono_of_mem_nhdsWithin
  refine mem_nhdsWithin.2 ⟨Iio (x+1), isOpen_Iio, by simp, ?_⟩
  rintro y ⟨hy1, hy2⟩
  exact Set.mem_uIcc.2 (Or.inl ⟨hy2, le_of_lt hy1⟩)

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_Fmono (f : ℝ → ℝ) (hf : DemandModel f) : MonotoneOn (F f) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : (0:ℝ) ≤ x := hx
  have hy' : (0:ℝ) ≤ y := hy
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (tc4_ii hf.continuousOn (le_refl 0) hx') (tc4_ii hf.continuousOn hx' hy')
  have h2 : 0 ≤ ∫ t in x..y, f t :=
    intervalIntegral.integral_nonneg hxy (fun u hu => le_of_lt (hf.pos u (le_trans hx' hu.1)))
  unfold F
  linarith

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_Fbar_pos (f : ℝ → ℝ) (hf : DemandModel f) {x : ℝ} (hx : 0 ≤ x) : 0 < Fbar f x := by
  have h1 : ∫ t in Ici (0:ℝ), f t = ∫ t in Ioi (0:ℝ), f t :=
    (setIntegral_congr_set Ioi_ae_eq_Ici).symm
  have hi : IntegrableOn f (Ioi 0) := hf.integrableOn.mono_set Ioi_subset_Ici_self
  have hu : Ioi (0:ℝ) = Ioc 0 x ∪ Ioi x := (Set.Ioc_union_Ioi_eq_Ioi hx).symm
  have hi1 : IntegrableOn f (Ioc 0 x) := hi.mono_set (by rw [hu]; exact subset_union_left)
  have hi2 : IntegrableOn f (Ioi x) := hi.mono_set (by rw [hu]; exact subset_union_right)
  have h2 : ∫ t in Ioi (0:ℝ), f t = (∫ t in Ioc 0 x, f t) + ∫ t in Ioi x, f t := by
    conv_lhs => rw [hu]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi1 hi2
  have h3 : 0 < ∫ t in Ioi x, f t := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi x)] f :=
      ae_restrict_of_forall_mem measurableSet_Ioi
        (fun t ht => le_of_lt (hf.pos t (le_trans hx (le_of_lt ht))))
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hi2]
    have : Ioi x ⊆ Function.support f ∩ Ioi x := fun t ht =>
      ⟨ne_of_gt (hf.pos t (le_trans hx (le_of_lt ht))), ht⟩
    exact lt_of_lt_of_le (by simp) (measure_mono this)
  have h4 : F f x = ∫ t in Ioc 0 x, f t := intervalIntegral.integral_of_le hx
  unfold Fbar
  have := hf.total
  linarith


open TradeCredit.Terms MeasureTheory Set in
theorem tc4_Fbar_cont (f : ℝ → ℝ) (hf : DemandModel f) : ContinuousOn (Fbar f) (Ici 0) :=
  continuousOn_const.sub (tc4_Fcont f hf)

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_Fhat_cont (f : ℝ → ℝ) (hf : DemandModel f) (αb : ℝ) :
    ContinuousOn (Fhatb f αb) (Ici 0) := by
  have hB := tc4_Fbar_cont f hf
  unfold Fhatb genFailureRate failureRate
  apply hB.mul
  apply continuousOn_const.sub
  apply continuousOn_const.mul
  apply continuousOn_id.mul
  exact hf.continuousOn.div hB (fun x hx => ne_of_gt (tc4_Fbar_pos f hf hx))

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_Fhat_anti (f : ℝ → ℝ) (hf : DemandModel f) (αb : ℝ) (hαb : 0 ≤ αb) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < Fhatb f αb y) :
    0 < Fhatb f αb x ∧ Fhatb f αb y ≤ Fhatb f αb x := by
  have hy0 : 0 ≤ y := le_trans hx hxy
  have hh : failureRate f x ≤ failureRate f y := hf.ifr hx hy0 hxy
  have hh0 : 0 ≤ failureRate f x :=
    div_nonneg (le_of_lt (hf.pos x hx)) (le_of_lt (tc4_Fbar_pos f hf hx))
  have hg : genFailureRate f x ≤ genFailureRate f y :=
    mul_le_mul hxy hh hh0 hy0
  have hBy := tc4_Fbar_pos f hf hy0
  have hBx := tc4_Fbar_pos f hf hx
  have hBle : Fbar f y ≤ Fbar f x := by
    have := tc4_Fmono f hf hx hy0 hxy
    unfold Fbar; linarith
  have hpos : 0 < 1 - αb * genFailureRate f y := by
    unfold Fhatb at hy
    by_contra hn
    push Not at hn
    nlinarith [mul_nonneg hBy.le (neg_nonneg.2 hn)]
  have hle : 1 - αb * genFailureRate f y ≤ 1 - αb * genFailureRate f x := by
    nlinarith [mul_le_mul_of_nonneg_left hg hαb]
  have h2 : Fhatb f αb y ≤ Fhatb f αb x :=
    mul_le_mul hBle hle hpos.le hBx.le
  exact ⟨lt_of_lt_of_le hy h2, h2⟩

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_part1 (f : ℝ → ℝ) (hf : DemandModel f)
    (αb K : ℝ) (hαb0 : 0 ≤ αb) (hK : 0 < K) :
    MonotoneOn (Cfun f αb K) {θ : ℝ | 0 ≤ θ ∧ 0 < Fhatb f αb θ} := by
  intro x hx y hy hxy
  obtain ⟨hx0, _⟩ := hx
  obtain ⟨hy0, hyp⟩ := hy
  obtain ⟨hxp, hanti⟩ := tc4_Fhat_anti f hf αb hαb0 hx0 hxy hyp
  have hc := tc4_Fhat_cont f hf αb
  have hI1 : 0 ≤ ∫ u in (0:ℝ)..x, Fhatb f αb u :=
    intervalIntegral.integral_nonneg hx0 (fun u hu =>
      le_of_lt (tc4_Fhat_anti f hf αb hαb0 hu.1 hu.2 hxp).1)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (tc4_ii hc (le_refl 0) hx0) (tc4_ii hc hx0 hy0)
  have hlow : (y - x) * Fhatb f αb y ≤ ∫ u in x..y, Fhatb f αb u := by
    have := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (c := Fhatb f αb y))
      (tc4_ii hc hx0 hy0) (fun u hu => (tc4_Fhat_anti f hf αb hαb0 (le_trans hx0 hu.1) hu.2 hyp).2)
    simpa using this
  unfold Cfun
  set a := Fhatb f αb x
  set b := Fhatb f αb y
  set A1 := K + ∫ u in (0:ℝ)..x, Fhatb f αb u with hA1
  have hA1p : 0 < A1 := by rw [hA1]; linarith
  have h1 : A1 / a ≤ A1 / b := div_le_div_of_nonneg_left hA1p.le hyp hanti
  have h2 : A1 / b + (y - x) ≤ (K + ∫ u in (0:ℝ)..y, Fhatb f αb u) / b := by
    rw [div_add' _ _ _ hyp.ne']
    apply div_le_div_of_nonneg_right _ hyp.le
    linarith
  linarith

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_prim (g : ℝ → ℝ) (hc : ContinuousOn g (Ici 0)) :
    ContinuousOn (fun y => ∫ t in (0:ℝ)..y, g t) (Ici 0) := by
  intro x hx
  have hx' : (0:ℝ) ≤ x := hx
  have hint : IntegrableOn g (uIcc 0 (x+1)) volume := by
    apply (hc.mono _).integrableOn_compact isCompact_uIcc
    intro y hy
    rcases Set.mem_uIcc.1 hy with h | h
    · exact h.1
    · exact le_trans (by linarith) h.1
  have h := intervalIntegral.continuousOn_primitive_interval hint
  have h2 : ContinuousWithinAt (fun y => ∫ t in (0:ℝ)..y, g t) (uIcc 0 (x+1)) x :=
    h x (Set.mem_uIcc.2 (Or.inl ⟨hx', by linarith⟩))
  apply h2.mono_of_mem_nhdsWithin
  refine mem_nhdsWithin.2 ⟨Iio (x+1), isOpen_Iio, by simp, ?_⟩
  rintro y ⟨hy1, hy2⟩
  exact Set.mem_uIcc.2 (Or.inl ⟨hy2, le_of_lt hy1⟩)

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_deriv (g : ℝ → ℝ) (hc : ContinuousOn g (Ici 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => ∫ t in (0:ℝ)..y, g t) (g x) x := by
  have hc' := hc.mono (Ioi_subset_Ici_self (a := (0:ℝ)))
  exact intervalIntegral.integral_hasDerivAt_right (tc4_ii hc le_rfl hx.le)
    (hc'.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc'.continuousAt (Ioi_mem_nhds hx))

open TradeCredit.Terms MeasureTheory Set in
theorem tc4_part2 (f : ℝ → ℝ) (hf : DemandModel f) (K : ℝ) (hK : 0 < K) :
    ConvexOn ℝ (Ici 0) (Cfun f 0 K) := by
  have hfun : Cfun f 0 K = fun θ => (K + ∫ x in (0:ℝ)..θ, Fbar f x) / Fbar f θ - θ := by
    funext θ; simp [Cfun, Fhatb]
  rw [hfun]
  have hB := tc4_Fbar_cont f hf
  have hI := tc4_prim _ hB
  have hBd : ∀ x : ℝ, 0 < x → HasDerivAt (Fbar f) (-f x) x := by
    intro x hx
    have := (tc4_deriv f hf.continuousOn hx).const_sub 1
    exact this
  have hCd : ∀ x : ℝ, 0 < x → HasDerivAt (fun θ => (K + ∫ x in (0:ℝ)..θ, Fbar f x) / Fbar f θ - θ)
      ((K + ∫ t in (0:ℝ)..x, Fbar f t) * failureRate f x * (Fbar f x)⁻¹) x := by
    intro x hx
    have hBp := tc4_Fbar_pos f hf hx.le
    have h1 := ((tc4_deriv _ hB hx).const_add K).div (hBd x hx) (ne_of_gt hBp)
    have h2 := h1.sub (hasDerivAt_id x)
    refine h2.congr_deriv ?_
    simp only [failureRate]
    field_simp
    ring
  apply MonotoneOn.convexOn_of_deriv (convex_Ici 0)
  · apply ContinuousOn.sub
    · apply ContinuousOn.div (continuousOn_const.add hI) hB
      exact fun x hx => ne_of_gt (tc4_Fbar_pos f hf hx)
    · exact continuousOn_id
  · intro x hx
    rw [interior_Ici] at hx
    exact (hCd x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    have hx' : (0:ℝ) < x := hx
    have hy' : (0:ℝ) < y := hy
    rw [(hCd x hx').deriv, (hCd y hy').deriv]
    have hBx := tc4_Fbar_pos f hf hx'.le
    have hBy := tc4_Fbar_pos f hf hy'.le
    have hIx : 0 ≤ ∫ t in (0:ℝ)..x, Fbar f t :=
      intervalIntegral.integral_nonneg hx'.le (fun u hu => (tc4_Fbar_pos f hf hu.1).le)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (tc4_ii hB (le_refl 0) hx'.le) (tc4_ii hB hx'.le hy'.le)
    have hxy' : 0 ≤ ∫ t in x..y, Fbar f t :=
      intervalIntegral.integral_nonneg hxy (fun u hu => (tc4_Fbar_pos f hf (le_trans hx'.le hu.1)).le)
    have hh : failureRate f x ≤ failureRate f y := hf.ifr hx'.le hy'.le hxy
    have hh0 : 0 ≤ failureRate f x := div_nonneg (hf.pos x hx'.le).le hBx.le
    have hBle : Fbar f y ≤ Fbar f x := by
      have := tc4_Fmono f hf hx'.le hy'.le hxy
      unfold Fbar; linarith
    have hinv : (Fbar f x)⁻¹ ≤ (Fbar f y)⁻¹ := inv_anti₀ hBy hBle
    have hinv0 : 0 ≤ (Fbar f x)⁻¹ := inv_nonneg.2 hBx.le
    have hh0y : 0 ≤ failureRate f y := le_trans hh0 hh
    have hAle : K + ∫ t in (0:ℝ)..x, Fbar f t ≤ K + ∫ t in (0:ℝ)..y, Fbar f t := by linarith
    have hA0 : 0 ≤ K + ∫ t in (0:ℝ)..x, Fbar f t := by linarith
    exact mul_le_mul (mul_le_mul hAle hh hh0 (le_trans hA0 hAle)) hinv hinv0
      (mul_nonneg (le_trans hA0 hAle) hh0y)

open TradeCredit.Terms in
theorem solution (f : ℝ → ℝ) (hf : TradeCredit.Terms.DemandModel f)
    (αb K : ℝ) (hαb0 : 0 ≤ αb) (hαb1 : αb ≤ 1) (hK : 0 < K) :
    MonotoneOn (Cfun f αb K) {θ : ℝ | 0 ≤ θ ∧ 0 < Fhatb f αb θ} ∧
      (αb = 0 → ConvexOn ℝ (Set.Ici 0) (Cfun f αb K)) := by
  refine ⟨tc4_part1 f hf αb K hαb0 hK, ?_⟩
  intro h
  subst h
  exact tc4_part2 f hf K hK
