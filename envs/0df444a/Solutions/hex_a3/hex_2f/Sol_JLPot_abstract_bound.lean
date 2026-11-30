-- Prove2me | solution 1 for JLPot.abstract_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:13:20.648211+00:00
-- url     : https://prove2.me/submissions/5c8e9b78-8ced-4604-a6ad-42a2016020e0

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework
import Definitions.hex_e0.hex_60.Def_JLPot_AB
import Theorems.hex_bb.hex_93.Thm_JLPot_kappa_exists
import Theorems.hex_96.hex_b5.Thm_JLPotAB_ab_density
import Theorems.hex_5f.hex_a9.Thm_JLPotAB_ab_noties
import Theorems.hex_24.hex_d1.Thm_JLPotAB_ab_lhs
import Theorems.hex_da.hex_84.Thm_JLPotAB_ab_loss_fresh
import Theorems.hex_26.hex_28.Thm_JLPotAB_ab_gamma_fresh

open MeasureTheory Set

namespace JLPotAB
open JLPot

variable {n : ℕ}

/-! ## Auxiliary definitions (to be published as a small Definition `JLPot_AB`) -/



/-! ## Proved helper lemmas -/

theorem bidCDF_mono (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) : Monotone (bidCDF μ w) := by
  intro a b hab
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (fun p (hp : p.2 ≤ a) => show p.2 ≤ b from le_trans hp hab))

theorem rate_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) (b : ℝ) : 0 ≤ rate μ w b :=
  div_nonneg ((bidCDF_mono μ w).deriv_nonneg) ENNReal.toReal_nonneg

theorem rate_meas (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (w : Fin (n + 1)) : Measurable (rate μ w) :=
  (measurable_deriv _).div (bidCDF_mono μ w).measurable

theorem srate_meas (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    Measurable (srate μ) := by
  unfold srate
  exact Finset.measurable_sum _ (fun w _ => rate_meas μ w)

theorem ell_meas (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    Measurable (ell μ) :=
  measurable_id.add (measurable_const.div (srate_meas μ))

theorem maxBid_meas : Measurable (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxBid : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => fun x : Fin (n + 1) → ℝ × ℝ => (x j).2) := by
    funext x; simp [maxBid, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun j _ => (measurable_pi_apply j).snd)

theorem maxVal_meas : Measurable (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) := by
  have : (maxVal : (Fin (n + 1) → ℝ × ℝ) → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => fun x : Fin (n + 1) → ℝ × ℝ => (x j).1) := by
    funext x; simp [maxVal, Finset.sup'_apply]
  rw [this]
  exact Finset.measurable_sup' _ (fun j _ => (measurable_pi_apply j).fst)

theorem meas_setlint (g : ℝ) (F : (Fin (n + 1) → ℝ × ℝ) → ℝ → ENNReal)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun y => ∫⁻ b in Ioi (max g (maxBid y)), F y b) := by
  have : (fun y => ∫⁻ b in Ioi (max g (maxBid y)), F y b) =
      fun y => ∫⁻ b, (if max g (maxBid y) < b then F y b else 0) := by
    funext y
    rw [← lintegral_indicator measurableSet_Ioi]
    rfl
  rw [this]
  refine Measurable.lintegral_prod_right' (f := fun p : (Fin (n + 1) → ℝ × ℝ) × ℝ =>
    if max g (maxBid p.1) < p.2 then F p.1 p.2 else 0) ?_
  refine Measurable.ite ?_ hF measurable_const
  exact measurableSet_lt ((measurable_const.max maxBid_meas).comp measurable_fst) measurable_snd

theorem gam_mono (κ : ℝ → ℝ) (hmono : Monotone κ) (hκ0 : ∀ x, 0 ≤ κ x) (h0 : κ 0 = 0)
    (hanti : ∀ x y, 0 < x → x ≤ y → κ y / y ≤ κ x / x) (b : ℝ) :
    Monotone (fun m => ENNReal.ofReal (m * κ (b / m))) := by
  intro m1 m2 hm
  simp only
  rcases le_or_gt m1 0 with h1 | h1
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h1 (hκ0 _))]
    exact zero_le
  apply ENNReal.ofReal_le_ofReal
  have h2 : 0 < m2 := lt_of_lt_of_le h1 hm
  rcases le_or_gt b 0 with hb | hb
  · have e1 : κ (b / m1) = 0 := le_antisymm (h0 ▸ hmono (div_nonpos_of_nonpos_of_nonneg hb h1.le)) (hκ0 _)
    have e2 : κ (b / m2) = 0 := le_antisymm (h0 ▸ hmono (div_nonpos_of_nonpos_of_nonneg hb h2.le)) (hκ0 _)
    rw [e1, e2]; simp
  · have hx2 : 0 < b / m2 := div_pos hb h2
    have hle : b / m2 ≤ b / m1 := div_le_div_of_nonneg_left hb.le h1 hm
    have := hanti (b / m2) (b / m1) hx2 hle
    have k1 : m1 * κ (b / m1) = b * (κ (b / m1) / (b / m1)) := by field_simp
    have k2 : m2 * κ (b / m2) = b * (κ (b / m2) / (b / m2)) := by field_simp
    rw [k1, k2]
    exact mul_le_mul_of_nonneg_left this hb.le


/-- Product rule for products of bid CDFs, in hazard-rate form. -/
theorem hasDerivAt_prod_rate (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (s : Finset (Fin (n + 1)))
    (b : ℝ) (hd : ∀ k ∈ s, DifferentiableAt ℝ (bidCDF μ k) b)
    (hpos : ∀ k ∈ s, bidCDF μ k b ≠ 0) :
    HasDerivAt (fun t => ∏ k ∈ s, bidCDF μ k t)
      ((∏ k ∈ s, bidCDF μ k b) * ∑ k ∈ s, rate μ k b) b := by
  classical
  have := HasDerivAt.fun_finsetProd (u := s) (f := fun k t => bidCDF μ k t)
    (f' := fun k => deriv (bidCDF μ k) b) (fun k hk => (hd k hk).hasDerivAt)
  have e : (∑ i ∈ s, (∏ j ∈ s.erase i, bidCDF μ j b) • deriv (bidCDF μ i) b) =
      (∏ k ∈ s, bidCDF μ k b) * ∑ k ∈ s, rate μ k b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [smul_eq_mul, rate, ← Finset.mul_prod_erase s _ hi]
    have := hpos i hi
    field_simp
  rw [e] at this
  exact this

theorem bidCDF_pos_of_top (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (b : ℝ) (hb : 0 < topCDF μ b)
    (k : Fin (n + 1)) : 0 < bidCDF μ k b := by
  rcases (ENNReal.toReal_nonneg : (0:ℝ) ≤ bidCDF μ k b).lt_or_eq with h | h
  · exact h
  · exfalso
    have : topCDF μ b = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h.symm
    linarith

theorem compCDF_nonneg (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (w : Fin (n + 1)) (t : ℝ) :
    0 ≤ compCDF μ w t := Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)

theorem top_eq_mul (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (w : Fin (n + 1)) (t : ℝ) :
    topCDF μ t = bidCDF μ w t * compCDF μ w t :=
  (Finset.mul_prod_erase Finset.univ (fun k => bidCDF μ k t) (Finset.mem_univ w)).symm

/-! ## Sorry'd children (statements to farm out) -/


/-- (B) Winner value: a.e. type `(v,b)` with `b > g` satisfies `F(b) ≤ (v - b) F'(b)`. -/
theorem ab_winner (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (w : Fin (n + 1)) :
    ∀ᵐ p ∂(μ w), g < p.2 → ∀ D, HasDerivAt (topCDF μ) D p.2 →
      topCDF μ p.2 ≤ (p.1 - p.2) * D := by
  have := h.prob
  filter_upwards [h.win w, h.val w] with p hwin hval hgb D hD
  set b := p.2 with hb
  set v := p.1 with hv
  have hvb : 0 ≤ v - b := by linarith [hval.2.2]
  -- key inequality for c ∈ (g, b)
  have key : ∀ c ∈ Ioo g b, topCDF μ c ≤ (v - b) * slope (topCDF μ) b c := by
    intro c hc
    have hw := hwin hgb c hc.1 hc.2.le
    have hBc := bidCDF_mono μ w hc.2.le
    have hB0 : 0 ≤ bidCDF μ w c := ENNReal.toReal_nonneg
    have hGb := compCDF_nonneg μ w b
    have hGc := compCDF_nonneg μ w c
    have hcb : 0 < b - c := by linarith [hc.2]
    rw [slope_def_field, top_eq_mul μ w b, top_eq_mul μ w c]
    have h1 : (b - c) * (bidCDF μ w c * compCDF μ w c) ≤
        (v - b) * (bidCDF μ w b * compCDF μ w b - bidCDF μ w c * compCDF μ w c) := by
      have h2 : (b - c) * compCDF μ w c ≤ (v - b) * (compCDF μ w b - compCDF μ w c) := by
        nlinarith
      have h3 : bidCDF μ w c * compCDF μ w b ≤ bidCDF μ w b * compCDF μ w b :=
        mul_le_mul_of_nonneg_right hBc hGb
      nlinarith [mul_le_mul_of_nonneg_left h2 hB0, mul_nonneg hvb (sub_nonneg.2 h3)]
    rw [show (v - b) * ((bidCDF μ w c * compCDF μ w c - bidCDF μ w b * compCDF μ w b) / (c - b)) =
      ((v - b) * (bidCDF μ w b * compCDF μ w b - bidCDF μ w c * compCDF μ w c)) / (b - c) by
        field_simp [hcb.ne', (show c - b ≠ 0 by linarith)]; ring]
    rw [le_div_iff₀ hcb]; linarith
  have hlim1 : Filter.Tendsto (slope (topCDF μ) b) (nhdsWithin b (Iio b)) (nhds D) :=
    (hasDerivAt_iff_tendsto_slope.1 hD).mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx))
  have hlim2 : Filter.Tendsto (topCDF μ) (nhdsWithin b (Iio b)) (nhds (topCDF μ b)) :=
    hD.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hlim1.const_mul (v - b)).sub hlim2
  have : 0 ≤ (v - b) * D - topCDF μ b := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hgb] with c hc
    linarith [key c hc]
  linarith

/-- (C) Holder constraint, derivative form. -/
theorem ab_holder (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V)
    (j : Fin (n + 1)) :
    ∀ᵐ p ∂(μ j), ∀ t D, max p.2 g < t → HasDerivAt (compCDF μ j) D t →
      (p.1 - t) * D ≤ compCDF μ j t := by
  filter_upwards [h.hold j] with p hp
  intro t D ht hD
  have hφ : HasDerivAt (fun s => (p.1 - s) * compCDF μ j s)
      ((-1) * compCDF μ j t + (p.1 - t) * D) t := by
    have := ((hasDerivAt_id t).const_sub p.1).fun_mul hD
    simpa using this
  have hanti : AntitoneOn (fun s => (p.1 - s) * compCDF μ j s) (Ici t) :=
    fun a ha b hb hab => hp a b (ht.le.trans ha) hab
  have hacc : AccPt t (Filter.principal (Ici t)) :=
    (uniqueDiffWithinAt_iff_accPt).1 (uniqueDiffWithinAt_Ici t)
  have := hφ.hasDerivWithinAt.nonpos_of_antitoneOn hacc hanti
  linarith





theorem amgm_aux (A y : ℝ) (hA : 0 ≤ A) (hy : 0 < y) : 2 * Real.sqrt A ≤ y * A + 1 / y := by
  set t := Real.sqrt A with ht
  have htA : t ^ 2 = A := Real.sq_sqrt hA
  have h1 : 2 * t * y ≤ (y * t) ^ 2 + 1 := by nlinarith [sq_nonneg (y * t - 1)]
  rw [← htA]
  have : y * t ^ 2 + 1 / y = ((y * t) ^ 2 + 1) / y := by field_simp
  rw [this, le_div_iff₀ hy]; nlinarith

theorem ab_pl (κ κ' : ℝ → ℝ) (hκ0 : ∀ x, 0 ≤ κ x) (hκ'0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ κ' x)
    (hK2 : ∀ x ∈ Ico (0:ℝ) 1, 1 ≤ κ' x + 2 * Real.sqrt (κ x / (1 - x)))
    (u r : Fin (n + 1) → ℝ) (hu : ∀ w, 0 ≤ u w) (hr : ∀ w, 0 ≤ r w) (b : ℝ) (hb : 0 ≤ b)
    (I : Fin (n + 1)) (hI : ∀ k, u k ≤ u I)
    (hhold : b < u I → (∑ w ∈ Finset.univ.erase I, r w) * (u I - b) ≤ 1) :
    ∑ w, r w * (max (u I) (b + 1 / ∑ k, r k) - max (b + 1 / ∑ k, r k) (u w)) ≤
      (∑ k, r k) * (u I * κ (b / u I)) + (if b < u I then κ' (b / u I) else 0) := by
  classical
  set S := ∑ k, r k with hS
  set M := u I with hM
  set ℓ := b + 1 / S with hℓ
  set s := ∑ w ∈ Finset.univ.erase I, r w with hs
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => hr k)
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun k _ => hr k)
  have hsS : s ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun k _ _ => hr k)
  -- step a,b
  have hLHS : ∑ w, r w * (max M ℓ - max ℓ (u w)) ≤ s * (max M ℓ - ℓ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I)]
    have hI0 : r I * (max M ℓ - max ℓ (u I)) = 0 := by rw [← hM, max_comm]; ring
    rw [hI0, zero_add, hs, Finset.sum_mul]
    refine Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_left ?_ (hr w))
    linarith [le_max_left ℓ (u w)]
  have hRHS1 : 0 ≤ S * (M * κ (b / M)) := mul_nonneg hS0 (mul_nonneg (hu I) (hκ0 _))
  refine hLHS.trans ?_
  by_cases hbM : b < M
  · have hMpos : 0 < M := lt_of_le_of_lt hb hbM
    have hx0 : 0 ≤ b / M := div_nonneg hb hMpos.le
    have hx1 : b / M < 1 := (div_lt_one hMpos).2 hbM
    rw [if_pos hbM]
    have hk' := hκ'0 (b / M) ⟨hx0, hx1.le⟩
    by_cases hML : M ≤ ℓ
    · rw [max_eq_right hML, sub_self, mul_zero]; positivity
    push Not at hML
    rw [max_eq_left hML.le]
    -- S > 0
    rcases hS0.lt_or_eq with hSpos | hS00
    swap
    · have : s = 0 := le_antisymm (hS00 ▸ hsS) hs0
      rw [this, zero_mul]; positivity
    set y := S * (M - b) with hy
    have hy1 : 1 < y := by
      have : 1 / S < M - b := by linarith
      rw [div_lt_iff₀ hSpos] at this; linarith
    have hypos : 0 < y := by linarith
    set A := κ (b / M) / (1 - b / M) with hA
    have hA0 : 0 ≤ A := div_nonneg (hκ0 _) (by linarith)
    have hMb : M - b ≠ 0 := by linarith
    have hM0 : M ≠ 0 := hMpos.ne'
    have hS00 : S ≠ 0 := hSpos.ne'
    have hSMk : S * (M * κ (b / M)) = y * A := by
      rw [hy, hA]
      have : (1 - b / M) = (M - b) / M := by field_simp
      rw [this, div_div_eq_mul_div]
      field_simp
    have hhold' := hhold hbM
    -- s(M - ℓ) ≤ 1 - 1/y
    have h1 : s * (M - ℓ) ≤ 1 - 1 / y := by
      have e : s * (M - ℓ) = s * (M - b) * (1 - 1 / y) := by
        rw [hℓ, hy]; field_simp; ring
      rw [e]
      have : 0 ≤ 1 - 1 / y := by
        rw [sub_nonneg, div_le_one hypos]; exact hy1.le
      nlinarith
    have h2 := amgm_aux A y hA0 hypos
    have h3 := hK2 (b / M) ⟨hx0, hx1⟩
    rw [hSMk]
    linarith
  · push Not at hbM
    rw [if_neg (not_lt.2 hbM), add_zero]
    have : max M ℓ - ℓ = 0 := by
      by_cases hS' : S = 0
      · rw [hℓ, hS', div_zero, add_zero, max_eq_right hbM, sub_self]
      · have : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS')
        have : M ≤ ℓ := by rw [hℓ]; have := one_div_pos.2 this; linarith
        rw [max_eq_right this, sub_self]
    rw [this, mul_zero]; exact hRHS1

theorem ftc_aux (κ κ' : ℝ → ℝ) (hcont : Continuous κ)
    (hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt κ (κ' x) x) (hc' : Continuous κ')
    (hκ'0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ κ' x) (t M : ℝ) (ht : 0 ≤ t) (htM : t < M) :
    ∫⁻ b in Ioi t, ENNReal.ofReal (if b < M then κ' (b / M) else 0) =
      ENNReal.ofReal (M * κ 1 - M * κ (t / M)) := by
  have hM : 0 < M := lt_of_le_of_lt ht htM
  have e1 : ∫⁻ b in Ioi t, ENNReal.ofReal (if b < M then κ' (b / M) else 0) =
      ∫⁻ b in Ioc t M, ENNReal.ofReal (κ' (b / M)) := by
    have hsplit : Ioi t = Ioc t M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi htM.le).symm
    rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
    have z : ∫⁻ b in Ioi M, ENNReal.ofReal (if b < M then κ' (b / M) else 0) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi (fun b hb => ?_)).trans lintegral_zero
      rw [if_neg (not_lt.2 (le_of_lt hb)), ENNReal.ofReal_zero]
    rw [z, add_zero]
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := t) (b := M))]
    refine setLIntegral_congr_fun measurableSet_Ioo (fun b hb => ?_)
    rw [if_pos hb.2]
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← intervalIntegral.integral_of_le htM.le]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => M * κ (x / M))
      (f' := fun x => κ' (x / M)) htM.le ?_ ?_ ?_]
    · simp only [div_self hM.ne']
    · exact (continuous_const.mul (hcont.comp (continuous_id.div_const M))).continuousOn
    · intro x hx
      have hx0 : 0 < x / M := div_pos (lt_of_le_of_lt ht hx.1) hM
      have hx1 : x / M < 1 := (div_lt_one hM).2 hx.2
      have := (hder (x / M) ⟨hx0, hx1⟩).comp x ((hasDerivAt_id x).div_const M)
      have h2 := this.const_mul M
      have hM0 : M ≠ 0 := hM.ne'
      have h3 : M * (κ' (x / M) * (1 / M)) = κ' (x / M) := by field_simp
      rw [h3] at h2
      exact h2
    · exact (hc'.comp (continuous_id.div_const M)).intervalIntegrable _ _
  · exact (hc'.comp (continuous_id.div_const M)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall (fun b hb => ?_))
    exact hκ'0 _ ⟨div_nonneg (ht.trans hb.1.le) hM.le, (div_le_one hM).2 hb.2⟩

theorem ab_ftc (κ κ' : ℝ → ℝ) (hcont : Continuous κ) (hκ0 : ∀ x, 0 ≤ κ x)
    (hκ1 : ∀ x, 1 ≤ x → κ x = Real.exp (-2))
    (hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt κ (κ' x) x) (hc' : Continuous κ')
    (hκ'0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ κ' x)
    (hmono : Monotone κ) (g c M : ℝ) (hg : 0 ≤ g) (hM : 0 ≤ M) :
    (if g < c then ENNReal.ofReal (M * κ (c / M)) else 0) +
      ∫⁻ b in Ioi (max g c), ENNReal.ofReal (if b < M then κ' (b / M) else 0) ≤
      ENNReal.ofReal (Real.exp (-2) * M) := by
  set t := max g c with ht
  have ht0 : 0 ≤ t := hg.trans (le_max_left _ _)
  rcases le_or_gt M t with hMt | htM
  · have z : ∫⁻ b in Ioi t, ENNReal.ofReal (if b < M then κ' (b / M) else 0) = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ioi (fun b hb => ?_)).trans lintegral_zero
      rw [if_neg (not_lt.2 (hMt.trans (le_of_lt hb))), ENNReal.ofReal_zero]
    rw [z, add_zero]
    split_ifs with hgc
    · have hct : c = t := by rw [ht, max_eq_right hgc.le]
      rcases hM.lt_or_eq with hMp | hM0
      · rw [hκ1 _ ((one_le_div hMp).2 (hct ▸ hMt)), mul_comm]
      · rw [← hM0]; simp
    · exact zero_le
  · have hMp : 0 < M := lt_of_le_of_lt ht0 htM
    rw [ftc_aux κ κ' hcont hder hc' hκ'0 t M ht0 htM, hκ1 1 le_rfl]
    have hint : 0 ≤ M * Real.exp (-2) - M * κ (t / M) := by
      have h1 : κ (t / M) ≤ Real.exp (-2) :=
        (hκ1 1 le_rfl) ▸ hmono ((div_le_one hMp).2 htM.le)
      nlinarith
    split_ifs with hgc
    · have hct : c = t := by rw [ht, max_eq_right hgc.le]
      rw [← hct] at hint ⊢
      rw [← ENNReal.ofReal_add (mul_nonneg hM (hκ0 _)) hint]
      apply le_of_eq; congr 1; ring
    · rw [zero_add]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [hκ0 (t / M)]

theorem pi_update {N : ℕ} {X : Type*} [MeasurableSpace X] (μ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (w : Fin N) (f : (Fin N → X) → ENNReal)
    (hf : Measurable f) :
    ∫⁻ y, f y ∂(Measure.pi μ) = ∫⁻ q, ∫⁻ y, f (Function.update y w q) ∂(Measure.pi μ) ∂(μ w) := by
  have hupd : Measurable (fun p : (Fin N → X) × X => Function.update p.1 w p.2) :=
    measurable_update'
  have hg : Measurable (fun y => ∫⁻ q, f (Function.update y w q) ∂(μ w)) :=
    (hf.comp hupd).lintegral_prod_right'
  have key : ∫⁻ y, f y ∂(Measure.pi μ) =
      ∫⁻ y, (∫⁻ q, f (Function.update y w q) ∂(μ w)) ∂(Measure.pi μ) := by
    refine lintegral_eq_of_lmarginal_eq {w} hf hg ?_
    funext x
    rw [lmarginal_singleton, lmarginal_singleton]
    simp only [Function.update_idem]
    rw [lintegral_const, measure_univ, mul_one]
  rw [key, lintegral_lintegral_swap]
  exact (hf.comp hupd).aemeasurable

theorem ab_ties_sum (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ℝ) (ψ : Fin (n + 1) → (Fin (n + 1) → ℝ × ℝ) → ENNReal) (hψ : ∀ w, Measurable (ψ w)) :
    ∑ w, ∫⁻ p, (if g < p.2 then ∫⁻ y, (if maxBid (Function.update y w p) ≤ p.2 then
        ψ w (Function.update y w p) else 0) ∂(Measure.pi μ) else 0) ∂(μ w) =
    ∫⁻ y, ∑ w, (if g < (y w).2 ∧ maxBid y ≤ (y w).2 then ψ w y else 0) ∂(Measure.pi μ) := by
  classical
  have hF : ∀ w, Measurable (fun y : Fin (n + 1) → ℝ × ℝ =>
      if g < (y w).2 ∧ maxBid y ≤ (y w).2 then ψ w y else 0) := by
    intro w
    refine Measurable.ite ?_ (hψ w) measurable_const
    exact (measurableSet_lt measurable_const (measurable_pi_apply w).snd).inter
      (measurableSet_le maxBid_meas (measurable_pi_apply w).snd)
  rw [lintegral_finsetSum _ (fun w _ => hF w)]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [pi_update μ w _ (hF w)]
  refine lintegral_congr (fun p => ?_)
  simp only [Function.update_self]
  by_cases hp : g < p.2
  · simp only [hp, true_and, if_true]
  · simp only [hp, false_and, if_false, lintegral_zero]

theorem ab_swap (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (g : ℝ) (r : Fin (n + 1) → ℝ → ℝ) (hr : ∀ w, Measurable (r w))
    (φ : Fin (n + 1) → (Fin (n + 1) → ℝ × ℝ) → ℝ → ENNReal)
    (hφ : ∀ w, Measurable (Function.uncurry (φ w))) :
    ∑ w, ∫⁻ b in Ioi g, ENNReal.ofReal (r w b) *
        ∫⁻ y, (if maxBid y ≤ b then φ w y b else 0) ∂(Measure.pi μ) =
      ∫⁻ y, (∫⁻ b in Ioi (max g (maxBid y)), ∑ w, ENNReal.ofReal (r w b) * φ w y b)
        ∂(Measure.pi μ) := by
  classical
  set G : Fin (n + 1) → (Fin (n + 1) → ℝ × ℝ) × ℝ → ENNReal := fun w p =>
    ENNReal.ofReal (r w p.2) * (if maxBid p.1 ≤ p.2 then φ w p.1 p.2 else 0) with hG
  have hGm : ∀ w, Measurable (G w) := fun w =>
    (ENNReal.measurable_ofReal.comp ((hr w).comp measurable_snd)).mul
      (Measurable.ite (measurableSet_le (maxBid_meas.comp measurable_fst) measurable_snd)
        (hφ w) measurable_const)
  have e1 : ∀ w, ∫⁻ b in Ioi g, ENNReal.ofReal (r w b) *
        ∫⁻ y, (if maxBid y ≤ b then φ w y b else 0) ∂(Measure.pi μ) =
      ∫⁻ y, (∫⁻ b in Ioi g, G w (y, b)) ∂(Measure.pi μ) := by
    intro w
    have : ∀ b, ENNReal.ofReal (r w b) *
        ∫⁻ y, (if maxBid y ≤ b then φ w y b else 0) ∂(Measure.pi μ) =
        ∫⁻ y, G w (y, b) ∂(Measure.pi μ) := by
      intro b
      rw [← lintegral_const_mul]
      exact (Measurable.ite (measurableSet_le maxBid_meas measurable_const)
        ((hφ w).comp (measurable_id.prodMk measurable_const)) measurable_const)
    simp_rw [this]
    rw [lintegral_lintegral_swap]
    exact ((hGm w).comp measurable_swap).aemeasurable
  simp_rw [e1]
  rw [← lintegral_finsetSum _ (fun w _ => (hGm w).lintegral_prod_right')]
  refine lintegral_congr (fun y => ?_)
  have hs := lintegral_finsetSum (μ := (volume : Measure ℝ).restrict (Ioi g)) Finset.univ
    (f := fun w b => G w (y, b)) (fun w _ => (hGm w).comp (measurable_const.prodMk measurable_id))
  rw [← hs]
  have e2 : (fun b => ∑ w, G w (y, b)) =
      (Ici (maxBid y)).indicator (fun b => ∑ w, ENNReal.ofReal (r w b) * φ w y b) := by
    funext b
    simp only [hG, indicator, mem_Ici]
    split_ifs <;> simp
  rw [e2, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  rcases le_or_gt (maxBid y) g with hc | hc
  · have : Ici (maxBid y) ∩ Ioi g = Ioi (max g (maxBid y)) := by
      rw [max_eq_left hc]
      ext b; simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      exact ⟨fun h => h.2, fun h => ⟨hc.trans h.le, h⟩⟩
    rw [this]
  · have : Ici (maxBid y) ∩ Ioi g = Ici (max g (maxBid y)) := by
      rw [max_eq_right hc.le]
      ext b; simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      exact ⟨fun h => h.1, fun h => ⟨h, hc.trans_le h⟩⟩
    rw [this, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

theorem ab_level (κ κ' : ℝ → ℝ) (hκ0 : ∀ x, 0 ≤ κ x) (hκ'0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ κ' x)
    (hK2 : ∀ x ∈ Ico (0:ℝ) 1, 1 ≤ κ' x + 2 * Real.sqrt (κ x / (1 - x)))
    (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ) (h : Reg μ g V) :
    ∀ᵐ y ∂(Measure.pi μ), ∀ᵐ b, b ∈ Ioi (max g (maxBid y)) →
      ∑ w, ENNReal.ofReal (rate μ w b) *
          ENNReal.ofReal (max (maxVal y) (ell μ b) - max (ell μ b) (y w).1) ≤
        ENNReal.ofReal (srate μ b) * ENNReal.ofReal (maxVal y * κ (b / maxVal y)) +
          ENNReal.ofReal (if b < maxVal y then κ' (b / maxVal y) else 0) := by
  classical
  have := h.prob
  have hy : ∀ᵐ y ∂(Measure.pi μ), ∀ j, (0 ≤ (y j).1) ∧
      (∀ t D, max (y j).2 g < t → HasDerivAt (compCDF μ j) D t →
        ((y j).1 - t) * D ≤ compCDF μ j t) :=
    ae_all_iff.2 (fun j => (measurePreserving_eval μ j).quasiMeasurePreserving.ae
      ((h.val j).and (ab_holder μ g V h j)) |>.mono (fun y hy => ⟨hy.1.1, hy.2⟩))
  have hd : ∀ᵐ b, ∀ k, DifferentiableAt ℝ (bidCDF μ k) b :=
    ae_all_iff.2 (fun k => (bidCDF_mono μ k).ae_differentiableAt)
  filter_upwards [hy] with y hy
  filter_upwards [hd] with b hd hbI
  have hbI' : max g (maxBid y) < b := hbI
  have hgb : g < b := lt_of_le_of_lt (le_max_left _ _) hbI'
  have hb0 : 0 ≤ b := h.g_nonneg.trans hgb.le
  have htop := h.top_pos b hgb
  have hBpos : ∀ k, 0 < bidCDF μ k b := bidCDF_pos_of_top μ b htop
  obtain ⟨I, -, hImax⟩ := Finset.exists_max_image Finset.univ (fun j => (y j).1)
    Finset.univ_nonempty
  have hMI : maxVal y = (y I).1 :=
    le_antisymm (Finset.sup'_le _ _ (fun j _ => hImax j (Finset.mem_univ j)))
      (Finset.le_sup' (fun j => (y j).1) (Finset.mem_univ I))
  set u : Fin (n + 1) → ℝ := fun j => (y j).1 with hu
  set r : Fin (n + 1) → ℝ := fun j => rate μ j b with hr
  have hhold : b < u I → (∑ w ∈ Finset.univ.erase I, r w) * (u I - b) ≤ 1 := by
    intro hbu
    have hIb : max (y I).2 g < b := by
      have : (y I).2 ≤ maxBid y := Finset.le_sup' (fun j => (y j).2) (Finset.mem_univ I)
      exact lt_of_le_of_lt (max_le_max this le_rfl) (by rw [max_comm]; exact hbI')
    have hder := hasDerivAt_prod_rate μ (Finset.univ.erase I) b (fun k _ => hd k)
      (fun k _ => (hBpos k).ne')
    have hG := (hy I).2 b _ hIb hder
    have hGpos : 0 < ∏ k ∈ Finset.univ.erase I, bidCDF μ k b :=
      Finset.prod_pos (fun k _ => hBpos k)
    change ((y I).1 - b) * ((∏ k ∈ Finset.univ.erase I, bidCDF μ k b) *
      ∑ k ∈ Finset.univ.erase I, rate μ k b) ≤ ∏ k ∈ Finset.univ.erase I, bidCDF μ k b at hG
    have : (∑ k ∈ Finset.univ.erase I, rate μ k b) * ((y I).1 - b) ≤ 1 := by
      by_contra hc; push Not at hc; nlinarith
    exact this
  have hpl := ab_pl κ κ' hκ0 hκ'0 hK2 u r (fun j => (hy j).1) (fun j => rate_nonneg μ j b) b hb0
    I (fun k => hImax k (Finset.mem_univ k)) hhold
  have hXnn : ∀ w, 0 ≤ max (maxVal y) (ell μ b) - max (ell μ b) (y w).1 := by
    intro w
    have : (y w).1 ≤ maxVal y := Finset.le_sup' (fun j => (y j).1) (Finset.mem_univ w)
    rw [sub_nonneg]
    exact max_le (le_max_right _ _) (this.trans (le_max_left _ _))
  have hSnn : 0 ≤ srate μ b := Finset.sum_nonneg (fun w _ => rate_nonneg μ w b)
  have hΓnn : 0 ≤ maxVal y * κ (b / maxVal y) :=
    mul_nonneg (hMI ▸ (hy I).1) (hκ0 _)
  have hKnn : 0 ≤ (if b < maxVal y then κ' (b / maxVal y) else 0) := by
    split_ifs with hbM
    · have hMp : 0 < maxVal y := lt_of_le_of_lt hb0 hbM
      exact hκ'0 _ ⟨div_nonneg hb0 hMp.le, (div_le_one hMp).2 hbM.le⟩
    · exact le_rfl
  simp_rw [← ENNReal.ofReal_mul (rate_nonneg μ _ b)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg (rate_nonneg μ w b) (hXnn w)),
    ← ENNReal.ofReal_mul hSnn, ← ENNReal.ofReal_add (mul_nonneg hSnn hΓnn) hKnn]
  apply ENNReal.ofReal_le_ofReal
  rw [hMI]
  exact hpl

end JLPotAB

open JLPotAB JLPot in
theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (g V : ℝ)
    (h : JLPot.Reg μ g V) :
    (∫ x, (if g < JLPot.maxBid x then JLPot.maxVal x else 0) ∂(Measure.pi μ)) -
      ∑ j, ∫ p, (if g < p.2 then p.1 * JLPot.compCDF μ j p.2 else 0) ∂(μ j) ≤
      Real.exp (-2) * ∫ x, JLPot.maxVal x ∂(Measure.pi μ) := by
  classical
  obtain ⟨κ, κ'0, hmono, hcont, hκ00, hbd, hκ1, hanti, hder0, hc'0, hκ'01, hK20⟩ :=
    JLPot.kappa_exists
  have := h.prob
  set κ' : ℝ → ℝ := fun x => κ'0 (max 0 (min x 1)) with hκ'def
  have hκ'eq : ∀ x ∈ Icc (0:ℝ) 1, κ' x = κ'0 x := fun x hx => by
    simp only [hκ'def, min_eq_left hx.2, max_eq_right hx.1]
  have hc' : Continuous κ' := hc'0.comp_continuous (by fun_prop)
    (fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  have hκ'0 : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ κ' x := fun x hx => by
    rw [hκ'eq x hx]; exact (hκ'01 x hx).1
  have hder : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt κ (κ' x) x := fun x hx => by
    rw [hκ'eq x (Ioo_subset_Icc_self hx)]; exact hder0 x hx
  have hK2 : ∀ x ∈ Ico (0:ℝ) 1, 1 ≤ κ' x + 2 * Real.sqrt (κ x / (1 - x)) := fun x hx => by
    rw [hκ'eq x (Ico_subset_Icc_self hx)]; exact hK20 x hx
  have hκ0 : ∀ x, 0 ≤ κ x := fun x => (hbd x).1
  -- potential and its measurability
  set φΓ : ℝ → ℝ → ENNReal := fun b m => ENNReal.ofReal (m * κ (b / m)) with hφΓ
  have hφΓm : Measurable (Function.uncurry φΓ) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.mul
      (hcont.measurable.comp (measurable_fst.div measurable_snd)))
  have hφΓmono : ∀ b, Monotone (φΓ b) := gam_mono κ hmono hκ0 hκ00 hanti
  -- a.e. bounds on values
  have hvals : ∀ᵐ y ∂(Measure.pi μ), ∀ j, 0 ≤ (y j).1 ∧ (y j).1 ≤ V :=
    ae_all_iff.2 (fun j => (measurePreserving_eval μ j).quasiMeasurePreserving.ae (h.val j)
      |>.mono (fun y hy => ⟨hy.1, hy.2.1⟩))
  have hM0 : ∀ᵐ y ∂(Measure.pi μ), 0 ≤ maxVal y := hvals.mono fun y hy =>
    le_trans (hy 0).1 (Finset.le_sup' (fun j => (y j).1) (Finset.mem_univ 0))
  have hMV : ∀ᵐ y ∂(Measure.pi μ), maxVal y ≤ V := hvals.mono fun y hy =>
    Finset.sup'_le _ _ (fun j _ => (hy j).2)
  have hMint : Integrable (fun y => Real.exp (-2) * maxVal y) (Measure.pi μ) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound maxVal_meas.aestronglyMeasurable V ?_
    filter_upwards [hM0, hMV] with y h1 h2
    rw [Real.norm_eq_abs, abs_of_nonneg h1]; exact h2
  -- the loss terms
  set Ψ : Fin (n + 1) → (Fin (n + 1) → ℝ × ℝ) → ℝ → ENNReal := fun w y b =>
    ENNReal.ofReal (max (maxVal y) (ell μ b) - max (ell μ b) (y w).1) with hΨ
  have hΨm : ∀ w, Measurable (Function.uncurry (Ψ w)) := fun w =>
    ENNReal.measurable_ofReal.comp
      (((maxVal_meas.comp measurable_fst).max ((ell_meas μ).comp measurable_snd)).sub
        (((ell_meas μ).comp measurable_snd).max ((measurable_pi_apply w).comp measurable_fst).fst))
  set A : (Fin (n + 1) → ℝ × ℝ) → ℝ → ENNReal := fun y b =>
    ENNReal.ofReal (srate μ b) * φΓ b (maxVal y) with hA
  set K : (Fin (n + 1) → ℝ × ℝ) → ℝ → ENNReal := fun y b =>
    ENNReal.ofReal (if b < maxVal y then κ' (b / maxVal y) else 0) with hK
  have hAm : ∀ y, Measurable (A y) := fun y =>
    (ENNReal.measurable_ofReal.comp (srate_meas μ)).mul
      (hφΓm.comp (measurable_id.prodMk measurable_const))
  have hKm : Measurable (Function.uncurry K) := by
    refine ENNReal.measurable_ofReal.comp (Measurable.ite ?_ ?_ measurable_const)
    · exact measurableSet_lt measurable_snd (maxVal_meas.comp measurable_fst)
    · exact hc'.measurable.comp (measurable_snd.div (maxVal_meas.comp measurable_fst))
  set FK : (Fin (n + 1) → ℝ × ℝ) → ENNReal := fun y => ∫⁻ b in Ioi (max g (maxBid y)), K y b
  have hFKm : Measurable FK := meas_setlint g K hKm
  set ΓT : (Fin (n + 1) → ℝ × ℝ) → ENNReal := fun y =>
    if g < maxBid y then φΓ (maxBid y) (maxVal y) else 0 with hΓT
  have hΓTm : Measurable ΓT :=
    Measurable.ite (measurableSet_lt measurable_const maxBid_meas)
      (hφΓm.comp (maxBid_meas.prodMk maxVal_meas)) measurable_const
  -- Step 1–3: loss ≤ ∫∫ (A + K)
  have step1 : ENNReal.ofReal ((∫ x, (if g < maxBid x then maxVal x else 0) ∂(Measure.pi μ)) -
      ∑ j, ∫ p, (if g < p.2 then p.1 * compCDF μ j p.2 else 0) ∂(μ j)) ≤
      ∫⁻ y, (∫⁻ b in Ioi (max g (maxBid y)), (A y b + K y b)) ∂(Measure.pi μ) := by
    refine (ab_lhs μ g V h).trans ?_
    refine (Finset.sum_le_sum (fun w _ => ab_loss_fresh μ g V h w)).trans ?_
    have hsw := ab_swap μ g (rate μ) (fun w => rate_meas μ w) Ψ hΨm
    refine le_of_eq_of_le hsw ?_
    refine lintegral_mono_ae ?_
    filter_upwards [ab_level κ κ' hκ0 hκ'0 hK2 μ g V h] with y hy
    refine lintegral_mono_ae ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hy] with b hb hbI
    exact hb hbI
  -- Step 4: split
  have step2 : ∫⁻ y, (∫⁻ b in Ioi (max g (maxBid y)), (A y b + K y b)) ∂(Measure.pi μ) =
      ∫⁻ y, (∫⁻ b in Ioi (max g (maxBid y)), A y b) ∂(Measure.pi μ) +
        ∫⁻ y, FK y ∂(Measure.pi μ) := by
    rw [← lintegral_add_right _ hFKm]
    refine lintegral_congr (fun y => ?_)
    exact lintegral_add_left (hAm y) _
  -- Step 5: coupling
  have step3 : ∫⁻ y, (∫⁻ b in Ioi (max g (maxBid y)), A y b) ∂(Measure.pi μ) ≤
      ∫⁻ y, ΓT y ∂(Measure.pi μ) := by
    have e1 : ∀ y, (∫⁻ b in Ioi (max g (maxBid y)), A y b) =
        ∫⁻ b in Ioi (max g (maxBid y)), ∑ w, ENNReal.ofReal (rate μ w b) * φΓ b (maxVal y) := by
      intro y
      refine lintegral_congr (fun b => ?_)
      simp only [hA, srate]
      rw [ENNReal.ofReal_sum_of_nonneg (fun w _ => rate_nonneg μ w b), Finset.sum_mul]
    simp_rw [e1]
    have hsw := ab_swap μ g (rate μ) (fun w => rate_meas μ w) (fun _ y b => φΓ b (maxVal y))
      (fun _ => hφΓm.comp (measurable_snd.prodMk (maxVal_meas.comp measurable_fst)))
    rw [← hsw]
    refine (Finset.sum_le_sum (fun w _ => ab_gamma_fresh μ g V h w φΓ hφΓm hφΓmono)).trans ?_
    rw [ab_ties_sum μ g (fun _ y => φΓ (maxBid y) (maxVal y))
      (fun _ => hφΓm.comp (maxBid_meas.prodMk maxVal_meas))]
    refine lintegral_mono_ae ?_
    filter_upwards [ab_noties μ g V h] with y hy
    by_cases hex : ∃ w0, g < (y w0).2 ∧ maxBid y ≤ (y w0).2
    · obtain ⟨w0, hw0⟩ := hex
      have hb0 : (y w0).2 = maxBid y :=
        le_antisymm (Finset.le_sup' (fun j => (y j).2) (Finset.mem_univ w0)) hw0.2
      rw [Finset.sum_eq_single w0]
      · have hg : g < maxBid y := hb0 ▸ hw0.1
        rw [if_pos hw0]; simp only [hΓT]; rw [if_pos hg]
      · intro w _ hw
        rw [if_neg]
        rintro ⟨h1, h2⟩
        have hbw : (y w).2 = maxBid y :=
          le_antisymm (Finset.le_sup' (fun j => (y j).2) (Finset.mem_univ w)) h2
        exact hw (hy w w0 h1 (hbw.trans hb0.symm))
      · intro hw; exact absurd (Finset.mem_univ w0) hw
    · push Not at hex
      rw [Finset.sum_eq_zero (fun w _ => if_neg (fun hw => absurd hw.2 (not_le.2 (hex w hw.1))))]
      exact zero_le
  -- Step 6: FTC per sample
  have step4 : ∫⁻ y, ΓT y ∂(Measure.pi μ) + ∫⁻ y, FK y ∂(Measure.pi μ) ≤
      ENNReal.ofReal (∫ y, Real.exp (-2) * maxVal y ∂(Measure.pi μ)) := by
    rw [← lintegral_add_left hΓTm, ofReal_integral_eq_lintegral_ofReal hMint
      (hM0.mono fun y hy => mul_nonneg (Real.exp_pos _).le hy)]
    refine lintegral_mono_ae ?_
    filter_upwards [hM0] with y hy
    exact ab_ftc κ κ' hcont hκ0 hκ1 hder hc' hκ'0 hmono g (maxBid y) (maxVal y) h.g_nonneg hy
  have hfin : ENNReal.ofReal ((∫ x, (if g < maxBid x then maxVal x else 0) ∂(Measure.pi μ)) -
      ∑ j, ∫ p, (if g < p.2 then p.1 * compCDF μ j p.2 else 0) ∂(μ j)) ≤
      ENNReal.ofReal (∫ y, Real.exp (-2) * maxVal y ∂(Measure.pi μ)) := by
    calc _ ≤ _ := step1
      _ = _ := step2
      _ ≤ ∫⁻ y, ΓT y ∂(Measure.pi μ) + ∫⁻ y, FK y ∂(Measure.pi μ) := by gcongr
      _ ≤ _ := step4
  rw [integral_const_mul] at hfin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    (integral_nonneg_of_ae hM0))).1 hfin
