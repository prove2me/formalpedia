-- Prove2me | solution 1 for TeleDriving.AsymLimited.appD1_piHat
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:09:51.718598+00:00
-- url     : https://prove2.me/submissions/5e27d20d-b5fb-440f-b293-93badf46d34d

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
import Definitions.hex_a0.hex_6a.Def_TeleDriving_AsymLimited_Aux
set_option autoImplicit false
namespace TeleDriving.AsymLimited


theorem seqLim {ι : Type*} (l : Filter ι) (h : ι → ℕ → ℝ) (b : ℕ → ℝ) (K : ι → ℕ) (r : ℝ)
    (hr : r < 1) (hK : Filter.Tendsto K l Filter.atTop)
    (h0 : ∀ᶠ i in l, ∀ k < K i, 0 ≤ h i k ∧ h i k ≤ r)
    (hb : ∀ k, Filter.Tendsto (fun i => h i k) l (nhds (b k)))
    (hb0 : ∀ k, 0 ≤ b k ∧ b k ≤ r) :
    Filter.Tendsto (fun i => ∑ j ∈ Finset.range (K i), ∏ k ∈ Finset.range (j+1), h i k) l
      (nhds (∑' j, ∏ k ∈ Finset.range (j+1), b k)) := by
  have hr0 : 0 ≤ r := le_trans (hb0 0).1 (hb0 0).2
  set F : ι → ℕ → ℝ := fun i j => if j < K i then ∏ k ∈ Finset.range (j+1), h i k else 0 with hF
  have hsum : ∀ i, ∑ j ∈ Finset.range (K i), ∏ k ∈ Finset.range (j+1), h i k = ∑' j, F i j := by
    intro i
    rw [tsum_eq_sum (s := Finset.range (K i))]
    · apply Finset.sum_congr rfl
      intro j hj
      simp [hF, Finset.mem_range.mp hj]
    · intro j hj
      simp [hF, Finset.mem_range.not.mp hj]
  simp_rw [hsum]
  have hs : Summable (fun j : ℕ => r ^ (j+1)) := by
    have := (summable_geometric_of_lt_one hr0 hr).mul_left r
    simpa [pow_succ, mul_comm] using this
  refine tendsto_tsum_of_dominated_convergence hs ?_ ?_
  · intro j
    have hev : ∀ᶠ i in l, j < K i := hK.eventually (Filter.eventually_gt_atTop j)
    have : Filter.Tendsto (fun i => ∏ k ∈ Finset.range (j+1), h i k) l
        (nhds (∏ k ∈ Finset.range (j+1), b k)) :=
      tendsto_finsetProd _ (fun k _ => hb k)
    refine this.congr' ?_
    filter_upwards [hev] with i hi
    simp [hF, hi]
  · filter_upwards [h0] with i hi j
    by_cases hj : j < K i
    · simp only [hF, hj, if_true, Real.norm_eq_abs]
      have : ∀ k ∈ Finset.range (j+1), 0 ≤ h i k ∧ h i k ≤ r := fun k hk =>
        hi k (lt_of_lt_of_le (Finset.mem_range.mp hk) hj)
      rw [abs_of_nonneg (Finset.prod_nonneg fun k hk => (this k hk).1)]
      calc ∏ k ∈ Finset.range (j+1), h i k ≤ ∏ k ∈ Finset.range (j+1), r :=
            Finset.prod_le_prod (fun k hk => (this k hk).1) (fun k hk => (this k hk).2)
        _ = r ^ (j+1) := by simp
    · simp only [hF, hj, if_false, norm_zero]
      positivity




theorem H_eq (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) (m : ℕ) (x : ℝ) (hx : x ≤ m) :
    H s lam m x = x / (lam * s * (1 + 1 / Real.sqrt ((m : ℝ) - x + 1))) := by
  have hw : (1 : ℝ) ≤ (m : ℝ) - x + 1 := by linarith
  have hq : 0 < Real.sqrt ((m : ℝ) - x + 1) := Real.sqrt_pos.mpr (by linarith)
  unfold H TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes
  generalize Real.sqrt ((m : ℝ) - x + 1) = q at hq ⊢
  by_cases h0 : x = 0
  · simp [h0]
  · have h1 : s / q + s ≠ 0 := by positivity
    have h2 : 1 + 1 / q ≠ 0 := by positivity
    field_simp
    ring

theorem H_nonneg_le (s lam alpha : ℝ) (hs : 0 < s) (hl : 0 < lam) (m : ℕ)
    (hm : (m : ℝ) ≤ alpha * (lam * s)) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ m) :
    0 ≤ H s lam m x ∧ H s lam m x ≤ alpha := by
  rw [H_eq s lam hs hl m x hx]
  have hq : 0 ≤ 1 / Real.sqrt ((m : ℝ) - x + 1) := by positivity
  have hc : 0 < lam * s := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have : x ≤ alpha * (lam * s) := le_trans hx hm
  have h2 : 0 ≤ alpha * (lam * s) * (1 / Real.sqrt ((m : ℝ) - x + 1)) := by
    have : 0 ≤ alpha := by
      by_contra hneg
      push Not at hneg
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    positivity
  nlinarith

theorem H_tendsto (s : ℝ) (hs : 0 < s) (m : ℝ → ℕ) (n : ℝ → ℝ) (γ : ℝ)
    (hn : Filter.Tendsto (fun lam => n lam / (lam * s)) Filter.atTop (nhds γ))
    (hm : Filter.Tendsto (fun lam => (m lam : ℝ) - n lam) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun lam => H s lam (m lam) (n lam)) Filter.atTop (nhds γ) := by
  have h1 : Filter.Tendsto (fun lam => 1 / Real.sqrt ((m lam : ℝ) - n lam + 1)) Filter.atTop (nhds 0) := by
    have : Filter.Tendsto (fun lam => Real.sqrt ((m lam : ℝ) - n lam + 1)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_add_const_right _ _ hm)
    exact this.inv_tendsto_atTop.congr (fun lam => by simp [one_div])
  have h2 : Filter.Tendsto (fun lam => (n lam / (lam * s)) / (1 + 1 / Real.sqrt ((m lam : ℝ) - n lam + 1)))
      Filter.atTop (nhds (γ / (1 + 0))) :=
    hn.div (tendsto_const_nhds.add h1) (by norm_num)
  rw [add_zero, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0, hm.eventually (Filter.eventually_ge_atTop 0)] with lam hl hle
  rw [H_eq s lam hs hl (m lam) (n lam) (by linarith)]
  have : 0 < lam * s := by positivity
  field_simp


open Filter Topology

theorem c_top (s : ℝ) (hs : 0 < s) : Tendsto (fun lam : ℝ => lam * s) atTop atTop :=
  tendsto_id.atTop_mul_const hs

theorem mLam_le (s alpha lam : ℝ) (hs : 0 < s) (ha : 0 < alpha) (hl : 0 < lam) :
    (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ≤ alpha * (lam * s) := by
  unfold TeleDriving.ScarceFleet.mLam
  have : 0 ≤ alpha * lam * s := by positivity
  have := Nat.floor_le this
  linarith [mul_assoc alpha lam s]

theorem mLam_ge (s alpha lam : ℝ) (hs : 0 < s) (ha : 0 < alpha) (hl : 0 < lam) :
    alpha * (lam * s) - 1 ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) := by
  unfold TeleDriving.ScarceFleet.mLam
  have := Nat.lt_floor_add_one (alpha * lam * s)
  linarith [mul_assoc alpha lam s]

theorem mLam_ratio (s alpha : ℝ) (hs : 0 < s) (ha : 0 < alpha) :
    Tendsto (fun lam : ℝ => (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) / (lam * s)) atTop (nhds alpha) := by
  have hlow : Tendsto (fun lam : ℝ => alpha - 1 / (lam * s)) atTop (nhds alpha) := by
    have : Tendsto (fun lam : ℝ => 1 / (lam * s)) atTop (nhds 0) := by
      exact (c_top s hs).inv_tendsto_atTop.congr (fun lam => by simp [one_div])
    simpa using (tendsto_const_nhds (x := alpha)).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with lam hl
    have hc : 0 < lam * s := by positivity
    rw [le_div_iff₀ hc]
    have := mLam_ge s alpha lam hs ha hl
    have e : (alpha - 1 / (lam * s)) * (lam * s) = alpha * (lam * s) - 1 := by field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with lam hl
    have hc : 0 < lam * s := by positivity
    rw [div_le_iff₀ hc]
    exact mLam_le s alpha lam hs ha hl

theorem mLam_top (s alpha : ℝ) (hs : 0 < s) (ha : 0 < alpha) :
    Tendsto (fun lam : ℝ => (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ)) atTop atTop := by
  have h1 : Tendsto (fun lam : ℝ => alpha * (lam * s) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((c_top s hs).const_mul_atTop ha)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_gt_atTop 0] with lam hl
  exact mLam_ge s alpha lam hs ha hl

/-- n/c limit by squeezing. -/
theorem n_ratio (s alpha a B : ℝ) (hs : 0 < s) (t n : ℝ → ℝ)
    (ht : Tendsto (fun lam => t lam / (lam * s)) atTop (nhds alpha))
    (h : ∀ᶠ lam in atTop, a * t lam - B ≤ n lam ∧ n lam ≤ a * t lam) :
    Tendsto (fun lam => n lam / (lam * s)) atTop (nhds (a * alpha)) := by
  have hB : Tendsto (fun lam : ℝ => B / (lam * s)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (c_top s hs)
  have hlow : Tendsto (fun lam => a * (t lam / (lam * s)) - B / (lam * s)) atTop (nhds (a * alpha)) := by
    simpa using (ht.const_mul a).sub hB
  have hup : Tendsto (fun lam => a * (t lam / (lam * s))) atTop (nhds (a * alpha)) := ht.const_mul a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [h, eventually_gt_atTop 0] with lam hh hl
    have hc : 0 < lam * s := by positivity
    rw [le_div_iff₀ hc]
    have e : (a * (t lam / (lam * s)) - B / (lam * s)) * (lam * s) = a * t lam - B := by field_simp
    linarith [hh.1]
  · filter_upwards [h, eventually_gt_atTop 0] with lam hh hl
    have hc : 0 < lam * s := by positivity
    rw [div_le_iff₀ hc]
    have e : a * (t lam / (lam * s)) * (lam * s) = a * t lam := by field_simp
    linarith [hh.2]



theorem location (s alpha : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (nstar : ℝ → ℝ)
    (hn : ∀ᶠ lam in Filter.atTop,
      nstar lam ∈ Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      IsMaxOn (H s lam (TeleDriving.ScarceFleet.mLam alpha s lam)) (Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ)) (nstar lam)) :
    Tendsto (fun lam => nstar lam / (lam * s)) atTop (nhds alpha) ∧
    Tendsto (fun lam => (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) - nstar lam) atTop atTop := by
  set M : ℝ → ℕ := fun lam => TeleDriving.ScarceFleet.mLam alpha s lam with hM
  have hMr : Tendsto (fun lam => (M lam : ℝ) / (lam * s)) atTop (nhds alpha) := mLam_ratio s alpha hs ha0
  have hMt : Tendsto (fun lam => (M lam : ℝ)) atTop atTop := mLam_top s alpha hs ha0
  have hMle : ∀ᶠ lam in atTop, (M lam : ℝ) ≤ alpha * (lam * s) := by
    filter_upwards [eventually_gt_atTop 0] with lam hl using mLam_le s alpha lam hs ha0 hl
  set L : ℝ → ℕ := fun lam => ⌊Real.sqrt (M lam : ℝ)⌋₊ with hL
  have hLt : Tendsto (fun lam => (L lam : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp hMt))
  have hsq : Tendsto (fun lam => 1 / Real.sqrt (M lam : ℝ)) atTop (nhds 0) := by
    exact (Real.tendsto_sqrt_atTop.comp hMt).inv_tendsto_atTop.congr (fun lam => by simp [one_div])
  have hLr : Tendsto (fun lam => (L lam : ℝ) / (lam * s)) atTop (nhds 0) := by
    have h2 : Tendsto (fun lam => 1 / Real.sqrt (M lam : ℝ) * ((M lam : ℝ) / (lam * s))) atTop (nhds (0 * alpha)) :=
      hsq.mul hMr
    rw [zero_mul] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with lam hl
      have : 0 < lam * s := by positivity
      positivity
    · filter_upwards [eventually_gt_atTop 0, hMt.eventually (eventually_ge_atTop 1)] with lam hl hM1
      have hc : 0 < lam * s := by positivity
      have hq : 0 < Real.sqrt (M lam : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have e : 1 / Real.sqrt (M lam : ℝ) * ((M lam : ℝ) / (lam * s)) = Real.sqrt (M lam : ℝ) / (lam * s) := by
        have := Real.mul_self_sqrt (show (0:ℝ) ≤ M lam by positivity)
        field_simp
        nlinarith
      rw [e]
      exact div_le_div_of_nonneg_right (Nat.floor_le (Real.sqrt_nonneg _)) hc.le
  set p : ℝ → ℝ := fun lam => (M lam : ℝ) - (L lam : ℝ) with hp
  have hpr : Tendsto (fun lam => p lam / (lam * s)) atTop (nhds alpha) := by
    have := hMr.sub hLr
    rw [sub_zero] at this
    refine this.congr (fun lam => ?_)
    simp only [hp]; ring
  have hHp : Tendsto (fun lam => H s lam (M lam) (p lam)) atTop (nhds alpha) :=
    H_tendsto s hs M p alpha hpr (by simpa [hp] using hLt)
  have hpmem : ∀ᶠ lam in atTop, p lam ∈ Set.Icc (0 : ℝ) (M lam : ℝ) := by
    filter_upwards [hMt.eventually (eventually_ge_atTop 1)] with lam hM1
    have h1 : (L lam : ℝ) ≤ Real.sqrt (M lam : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (M lam : ℝ) ≤ (M lam : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have h3 : (0:ℝ) ≤ (L lam : ℝ) := by positivity
    simp only [hp, Set.mem_Icc]
    constructor <;> linarith
  have hHt : Tendsto (fun lam => H s lam (M lam) (nstar lam)) atTop (nhds alpha) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hHp tendsto_const_nhds ?_ ?_
    · filter_upwards [hn, hpmem] with lam h1 h2
      exact isMaxOn_iff.mp h1.2 _ h2
    · filter_upwards [hn, hMle, eventually_gt_atTop 0] with lam h1 h2 hl
      exact (H_nonneg_le s lam alpha hs hl (M lam) h2 _ h1.1.1 h1.1.2).2
  have htr : Tendsto (fun lam => nstar lam / (lam * s)) atTop (nhds alpha) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hHt hMr ?_ ?_
    · filter_upwards [hn, eventually_gt_atTop 0] with lam h1 hl
      have hc : 0 < lam * s := by positivity
      rw [H_eq s lam hs hl _ _ h1.1.2]
      have hq : 0 ≤ 1 / Real.sqrt ((M lam : ℝ) - nstar lam + 1) := by positivity
      exact div_le_div_of_nonneg_left h1.1.1 hc (le_mul_of_one_le_right hc.le (by linarith))
    · filter_upwards [hn, eventually_gt_atTop 0] with lam h1 hl
      have hc : 0 < lam * s := by positivity
      exact div_le_div_of_nonneg_right h1.1.2 hc.le
  refine ⟨htr, ?_⟩
  -- u_t → 0
  set u : ℝ → ℝ := fun lam => 1 / Real.sqrt ((M lam : ℝ) - nstar lam + 1) with hu
  have hquot : Tendsto (fun lam => (nstar lam / (lam * s)) / H s lam (M lam) (nstar lam)) atTop (nhds (alpha / alpha)) :=
    htr.div hHt ha0.ne'
  rw [div_self ha0.ne'] at hquot
  have hu0 : Tendsto u atTop (nhds 0) := by
    have := hquot.sub_const 1
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [hn, eventually_gt_atTop 0, hHt.eventually (lt_mem_nhds ha0)] with lam h1 hl hH
    have hc : 0 < lam * s := by positivity
    have hHe := H_eq s lam hs hl _ _ h1.1.2
    have ht0 : nstar lam ≠ 0 := by
      intro h
      rw [hHe, h] at hH
      simp at hH
    have hq : 0 < Real.sqrt ((M lam : ℝ) - nstar lam + 1) := Real.sqrt_pos.mpr (by linarith [h1.1.2])
    show (nstar lam / (lam * s)) / H s lam (M lam) (nstar lam) - 1 = u lam
    rw [hHe]
    simp only [hu]
    generalize Real.sqrt ((M lam : ℝ) - nstar lam + 1) = q at hq ⊢
    have h2 : 1 + 1 / q ≠ 0 := by positivity
    field_simp
    ring
  have hupos : ∀ᶠ lam in atTop, u lam ∈ Set.Ioi (0:ℝ) := by
    filter_upwards [hn] with lam h1
    have hq : 0 < Real.sqrt ((M lam : ℝ) - nstar lam + 1) := Real.sqrt_pos.mpr (by linarith [h1.1.2])
    exact one_div_pos.mpr hq
  have hu1 : Tendsto u atTop (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_iff.2 ⟨hu0, hupos⟩
  have hinv := hu1.inv_tendsto_nhdsGT_zero
  have hsqrt : Tendsto (fun lam => Real.sqrt ((M lam : ℝ) - nstar lam + 1)) atTop atTop :=
    hinv.congr (fun lam => by simp [hu])
  have hw : Tendsto (fun lam => (M lam : ℝ) - nstar lam + 1) atTop atTop := by
    refine ((tendsto_pow_atTop (n := 2) two_ne_zero).comp hsqrt).congr' ?_
    filter_upwards [hn] with lam h1
    simp only [Function.comp]
    exact Real.sq_sqrt (by linarith [h1.1.2])
  have := tendsto_atTop_add_const_right atTop (-1) hw
  refine this.congr (fun lam => by ring)




theorem sum_w_eq (r : ℕ → ℝ) (hr : ∀ k, 1 ≤ k → r k ≠ 0) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), ∏ k ∈ Finset.Icc 1 i, r k =
      (∏ k ∈ Finset.Icc 1 N, r k) *
        (1 + ∑ j ∈ Finset.range N, ∏ t ∈ Finset.range (j + 1), 1 / r (N - t)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN1 : r (N + 1) ≠ 0 := hr _ (by omega)
    have hw : ∏ k ∈ Finset.Icc 1 (N + 1), r k = (∏ k ∈ Finset.Icc 1 N, r k) * r (N + 1) := by
      exact Finset.prod_Icc_succ_top (by omega) _
    have hs : ∑ j ∈ Finset.range (N + 1), ∏ t ∈ Finset.range (j + 1), 1 / r (N + 1 - t) =
        (1 / r (N + 1)) * (1 + ∑ j ∈ Finset.range N, ∏ t ∈ Finset.range (j + 1), 1 / r (N - t)) := by
      rw [Finset.sum_range_succ', mul_add, mul_one, Finset.mul_sum]
      have : ∀ j ∈ Finset.range N, ∏ t ∈ Finset.range (j + 1 + 1), 1 / r (N + 1 - t) =
          1 / r (N + 1) * ∏ t ∈ Finset.range (j + 1), 1 / r (N - t) := by
        intro j _
        rw [Finset.prod_range_succ' _ (j + 1), mul_comm]
        simp
      rw [Finset.sum_congr rfl this]
      simp
      ring
    rw [Finset.sum_range_succ, ih, hw, hs]
    field_simp
    ring

theorem piMN_eq (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) (M N : ℕ) :
    TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam M N N =
      1 / (1 + ∑ j ∈ Finset.range N, ∏ t ∈ Finset.range (j + 1),
        1 / TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam M ((N - t : ℕ) : ℝ)) := by
  set r : ℕ → ℝ := fun k => TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam M (k : ℝ) with hrdef
  have hr : ∀ k, 1 ≤ k → r k ≠ 0 := by
    intro k hk
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    simp only [hrdef, TeleDriving.ScarceFleet.rho, TeleDriving.ScarceFleet.muBesbes]
    have : 0 < Real.sqrt ((M : ℝ) - k + 1) ∨ Real.sqrt ((M : ℝ) - k + 1) = 0 :=
      (Real.sqrt_nonneg _).lt_or_eq.imp id Eq.symm
    have h2 : 0 < s / Real.sqrt ((M : ℝ) - k + 1) + s := by
      have : 0 ≤ s / Real.sqrt ((M : ℝ) - k + 1) := div_nonneg hs.le (Real.sqrt_nonneg _)
      linarith
    positivity
  have h1 := sum_w_eq r hr N
  have hw : ∀ i, TeleDriving.ScarceFleet.weight (TeleDriving.ScarceFleet.muBesbes s) lam M i =
      ∏ k ∈ Finset.Icc 1 i, r k := fun i => rfl
  have hsum : ∑ i ∈ Finset.range (N + 1), ∏ k ∈ Finset.Icc 1 i, r k =
      1 + ∑ i ∈ Finset.Icc 1 N, ∏ k ∈ Finset.Icc 1 i, r k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    have : Finset.Ico (0 + 1) (N + 1) = Finset.Icc 1 N := by
      ext x; simp
    rw [this]; simp
  unfold TeleDriving.ScarceFleet.piMN
  simp only [hw]
  rw [← hsum, h1]
  have hN : (∏ k ∈ Finset.Icc 1 N, r k) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k hk => hr k (Finset.mem_Icc.mp hk).1)
  rw [div_mul_eq_div_div, div_self hN]

theorem geom_prod_tsum (b : ℝ) (h0 : 0 ≤ b) (h1 : b < 1) :
    ∑' j : ℕ, ∏ k ∈ Finset.range (j + 1), b = b / (1 - b) := by
  have : ∀ j : ℕ, ∏ k ∈ Finset.range (j + 1), b = b * b ^ j := by
    intro j; simp [pow_succ, mul_comm]
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  field_simp

open Filter Topology in
theorem main (s alpha : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (nstar : ℝ → ℝ)
    (hn : ∀ᶠ lam in Filter.atTop,
      nstar lam ∈ Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      IsMaxOn (H s lam (TeleDriving.ScarceFleet.mLam alpha s lam)) (Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ)) (nstar lam))
    (eps : ℝ) (heps0 : 0 < eps) (heps1 : eps < 1) :
    Filter.Tendsto (fun lam : ℝ => piHat s alpha eps lam (nstar lam)) Filter.atTop
      (nhds (1 - (1 - eps) / (1 / alpha))) ∧
    (∀ᶠ lam in Filter.atTop,
      TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊nstar lam⌋₊ ⌊nstar lam⌋₊ <
        piHat s alpha eps lam (nstar lam)) := by
  obtain ⟨hloc1, hloc2⟩ := location s alpha hs ha0 ha1 nstar hn
  set M : ℝ → ℕ := fun lam => TeleDriving.ScarceFleet.mLam alpha s lam with hM
  set t : ℝ → ℝ := nstar with ht
  have hMle : ∀ᶠ lam in atTop, (M lam : ℝ) ≤ alpha * (lam * s) := by
    filter_upwards [eventually_gt_atTop 0] with lam hl using mLam_le s alpha lam hs ha0 hl
  have htop : Tendsto t atTop atTop := by
    have := hloc1.pos_mul_atTop ha0 (c_top s hs)
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with lam hl
    have : 0 < lam * s := by positivity
    show t lam / (lam * s) * (lam * s) = t lam
    field_simp
  set Nf : ℝ → ℕ := fun lam => ⌊t lam⌋₊ with hNf
  set zf : ℝ → ℕ := fun lam => ⌊(1 - eps) * t lam⌋₊ with hzf
  have hN : Tendsto Nf atTop atTop := tendsto_nat_floor_atTop.comp htop
  have ht0 : ∀ᶠ lam in atTop, 0 ≤ t lam ∧ t lam ≤ M lam := by
    filter_upwards [hn] with lam h1 using ⟨h1.1.1, h1.1.2⟩
  have heps : 0 ≤ 1 - eps := by linarith
  -- fixed-index limits
  have hHk : ∀ k : ℕ, Tendsto (fun lam => H s lam (M lam) ((Nf lam - k : ℕ) : ℝ)) atTop (nhds alpha) := by
    intro k
    have h1 := n_ratio s alpha 1 ((k : ℝ) + 1) hs t (fun lam => ((Nf lam - k : ℕ) : ℝ)) hloc1 (by
      filter_upwards [hN.eventually (eventually_ge_atTop k), ht0] with lam hk h0
      have e : ((Nf lam - k : ℕ) : ℝ) = (Nf lam : ℝ) - k := Nat.cast_sub hk
      have f1 : (Nf lam : ℝ) ≤ t lam := Nat.floor_le h0.1
      have f2 : t lam < (Nf lam : ℝ) + 1 := Nat.lt_floor_add_one _
      simp only [e]
      constructor <;> linarith)
    rw [one_mul] at h1
    refine H_tendsto s hs M _ alpha h1 ?_
    refine tendsto_atTop_mono' _ ?_ hloc2
    filter_upwards [hN.eventually (eventually_ge_atTop k), ht0] with lam hk h0
    have f1 : (Nf lam : ℝ) ≤ t lam := Nat.floor_le h0.1
    have : (((Nf lam - k : ℕ) : ℝ)) ≤ (Nf lam : ℝ) := by exact_mod_cast Nat.sub_le _ _
    linarith
  have hHz : Tendsto (fun lam => H s lam (M lam) (zf lam : ℝ)) atTop (nhds ((1 - eps) * alpha)) := by
    have h1 := n_ratio s alpha (1 - eps) 1 hs t (fun lam => (zf lam : ℝ)) hloc1 (by
      filter_upwards [ht0] with lam h0
      have f1 : (zf lam : ℝ) ≤ (1 - eps) * t lam := Nat.floor_le (by nlinarith [h0.1])
      have f2 : (1 - eps) * t lam < (zf lam : ℝ) + 1 := Nat.lt_floor_add_one _
      constructor <;> linarith)
    refine H_tendsto s hs M _ _ h1 ?_
    refine tendsto_atTop_mono' _ ?_ hloc2
    filter_upwards [ht0] with lam h0
    have f1 : (zf lam : ℝ) ≤ (1 - eps) * t lam := Nat.floor_le (by nlinarith [h0.1])
    nlinarith [h0.1]
  -- uniform bounds
  have hbd : ∀ᶠ lam in atTop, ∀ k < Nf lam, 0 ≤ H s lam (M lam) ((Nf lam - k : ℕ) : ℝ) ∧
      H s lam (M lam) ((Nf lam - k : ℕ) : ℝ) ≤ alpha := by
    filter_upwards [ht0, hMle, eventually_gt_atTop 0] with lam h0 h2 hl k hk
    have f1 : (Nf lam : ℝ) ≤ t lam := Nat.floor_le h0.1
    have : (((Nf lam - k : ℕ) : ℝ)) ≤ (Nf lam : ℝ) := by exact_mod_cast Nat.sub_le _ _
    exact H_nonneg_le s lam alpha hs hl (M lam) h2 _ (by positivity) (by linarith [h0.2])
  have hK2 : Tendsto (fun lam => Nf lam - zf lam) atTop atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).mp ?_
    have h1 : Tendsto (fun lam => eps * t lam + (-1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (htop.const_mul_atTop heps0)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [ht0] with lam h0
    have f1 : (Nf lam : ℝ) ≤ t lam := Nat.floor_le h0.1
    have f2 : t lam < (Nf lam : ℝ) + 1 := Nat.lt_floor_add_one _
    have f3 : (zf lam : ℝ) ≤ (1 - eps) * t lam := Nat.floor_le (by nlinarith [h0.1])
    have hz : zf lam ≤ Nf lam := Nat.floor_mono (by nlinarith [h0.1])
    rw [Nat.cast_sub hz]
    nlinarith
  have hβ0 : 0 ≤ (1 - eps) * alpha := by positivity
  have hβ1 : (1 - eps) * alpha < 1 := by nlinarith
  have hβa : (1 - eps) * alpha < alpha := by nlinarith
  -- the three sums
  have hT := seqLim atTop (fun lam k => H s lam (M lam) ((Nf lam - k : ℕ) : ℝ)) (fun _ => alpha) Nf alpha ha1 hN
    hbd hHk (fun k => ⟨ha0.le, le_rfl⟩)
  have hNum := seqLim atTop (fun lam k => H s lam (M lam) ((Nf lam - k : ℕ) : ℝ)) (fun _ => alpha) (fun lam => Nf lam - zf lam)
    alpha ha1 hK2 (by filter_upwards [hbd] with lam h k hk using h k (lt_of_lt_of_le hk (Nat.sub_le _ _))) hHk
    (fun k => ⟨ha0.le, le_rfl⟩)
  have hrr : (1 + (1 - eps) * alpha) / 2 < 1 := by linarith
  have hDen := seqLim atTop (fun lam (_ : ℕ) => H s lam (M lam) (zf lam : ℝ)) (fun _ => (1 - eps) * alpha)
    (fun lam => Nf lam - zf lam) ((1 + (1 - eps) * alpha) / 2) hrr hK2
    (by
      filter_upwards [ht0, hMle, eventually_gt_atTop 0, hHz.eventually (gt_mem_nhds (show (1 - eps) * alpha < (1 + (1 - eps) * alpha) / 2 by linarith))]
        with lam h0 h2 hl h3 k hk
      have f3 : (zf lam : ℝ) ≤ (1 - eps) * t lam := Nat.floor_le (by nlinarith [h0.1])
      have := H_nonneg_le s lam alpha hs hl (M lam) h2 (zf lam : ℝ) (by positivity)
        (by nlinarith [h0.1, h0.2])
      exact ⟨this.1, h3.le⟩)
    (fun _ => hHz) (fun _ => ⟨hβ0, by linarith⟩)
  rw [geom_prod_tsum alpha ha0.le ha1] at hT hNum
  rw [geom_prod_tsum _ hβ0 hβ1] at hDen
  have hDen' : Tendsto (fun lam => ∑ i ∈ Finset.range (Nf lam - zf lam), (H s lam (M lam) (zf lam : ℝ)) ^ (i + 1))
      atTop (nhds (((1 - eps) * alpha) / (1 - (1 - eps) * alpha))) := by
    refine hDen.congr (fun lam => ?_)
    simp
  -- pi
  have hpi : ∀ᶠ lam in atTop, TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (M lam) (Nf lam) (Nf lam) =
      1 / (1 + ∑ j ∈ Finset.range (Nf lam), ∏ k ∈ Finset.range (j + 1), H s lam (M lam) ((Nf lam - k : ℕ) : ℝ)) := by
    filter_upwards [eventually_gt_atTop 0] with lam hl
    exact piMN_eq s lam hs hl (M lam) (Nf lam)
  have h1a : (1 - alpha) ≠ 0 := by linarith
  have h1b : (1 - (1 - eps) * alpha) ≠ 0 := by linarith
  have hpiL : Tendsto (fun lam => TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (M lam) (Nf lam) (Nf lam))
      atTop (nhds (1 - alpha)) := by
    have h1 : Tendsto (fun lam => 1 / (1 + ∑ j ∈ Finset.range (Nf lam), ∏ k ∈ Finset.range (j + 1), H s lam (M lam) ((Nf lam - k : ℕ) : ℝ)))
        atTop (nhds (1 / (1 + alpha / (1 - alpha)))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hT) (by
        have : 0 < 1 + alpha / (1 - alpha) := by
          have : 0 < alpha / (1 - alpha) := div_pos ha0 (by linarith)
          linarith
        exact this.ne')
    have e : 1 / (1 + alpha / (1 - alpha)) = 1 - alpha := by field_simp; ring
    rw [e] at h1
    exact h1.congr' (by filter_upwards [hpi] with lam h using h.symm)
  have hNumL : Tendsto (fun lam => 1 + ∑ i ∈ Finset.range (Nf lam - zf lam), ∏ k ∈ Finset.range (i + 1), H s lam (M lam) ((Nf lam - k : ℕ) : ℝ))
      atTop (nhds (1 + alpha / (1 - alpha))) := tendsto_const_nhds.add hNum
  have hDenL : Tendsto (fun lam => 1 + ∑ i ∈ Finset.range (Nf lam - zf lam), (H s lam (M lam) (zf lam : ℝ)) ^ (i + 1))
      atTop (nhds (1 + ((1 - eps) * alpha) / (1 - (1 - eps) * alpha))) := tendsto_const_nhds.add hDen'
  have hposD : 0 < 1 + ((1 - eps) * alpha) / (1 - (1 - eps) * alpha) := by
    have : 0 ≤ ((1 - eps) * alpha) / (1 - (1 - eps) * alpha) := div_nonneg hβ0 (by linarith)
    linarith
  have hR := hNumL.div hDenL hposD.ne'
  have hpiHat : ∀ lam, piHat s alpha eps lam (t lam) =
      TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (M lam) (Nf lam) (Nf lam) *
        ((1 + ∑ i ∈ Finset.range (Nf lam - zf lam), ∏ k ∈ Finset.range (i + 1), H s lam (M lam) ((Nf lam - k : ℕ) : ℝ)) /
         (1 + ∑ i ∈ Finset.range (Nf lam - zf lam), (H s lam (M lam) (zf lam : ℝ)) ^ (i + 1))) := by
    intro lam
    unfold piHat
    rw [mul_div_assoc]
    rfl
  have hL1 : (1 + alpha / (1 - alpha)) / (1 + ((1 - eps) * alpha) / (1 - (1 - eps) * alpha)) =
      (1 - (1 - eps) * alpha) / (1 - alpha) := by
    have e1 : 1 + alpha / (1 - alpha) = 1 / (1 - alpha) := by field_simp; ring
    have e2 : 1 + ((1 - eps) * alpha) / (1 - (1 - eps) * alpha) = 1 / (1 - (1 - eps) * alpha) := by
      field_simp; ring
    rw [e1, e2]
    field_simp
  rw [hL1] at hR
  constructor
  · have := hpiL.mul hR
    have e : (1 - alpha) * ((1 - (1 - eps) * alpha) / (1 - alpha)) = 1 - (1 - eps) / (1 / alpha) := by
      field_simp
    rw [e] at this
    exact this.congr (fun lam => (hpiHat lam).symm)
  · have hgt : 1 < (1 - (1 - eps) * alpha) / (1 - alpha) := by
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
    filter_upwards [hR.eventually (lt_mem_nhds hgt), hpiL.eventually (lt_mem_nhds (show 0 < 1 - alpha by linarith))]
      with lam h1 h2
    rw [hpiHat lam]
    have h3 := mul_lt_mul_of_pos_left h1 h2
    rw [mul_one] at h3
    exact h3


end TeleDriving.AsymLimited

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha0 : 0 < alpha) (ha1 : alpha < 1)
    (nstar : ℝ → ℝ)
    (hn : ∀ᶠ lam in Filter.atTop,
      nstar lam ∈ Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      IsMaxOn (TeleDriving.AsymLimited.H s lam (TeleDriving.ScarceFleet.mLam alpha s lam)) (Set.Icc (0 : ℝ) (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ)) (nstar lam))
    (eps : ℝ) (heps0 : 0 < eps) (heps1 : eps < 1) :
    Filter.Tendsto (fun lam : ℝ => TeleDriving.AsymLimited.piHat s alpha eps lam (nstar lam)) Filter.atTop
      (nhds (1 - (1 - eps) / (1 / alpha))) ∧
    (∀ᶠ lam in Filter.atTop,
      TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊nstar lam⌋₊ ⌊nstar lam⌋₊ <
        TeleDriving.AsymLimited.piHat s alpha eps lam (nstar lam)) :=
  TeleDriving.AsymLimited.main s alpha hs ha0 ha1 nstar hn eps heps0 heps1
