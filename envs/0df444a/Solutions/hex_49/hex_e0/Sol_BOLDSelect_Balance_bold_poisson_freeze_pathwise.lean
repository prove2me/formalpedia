-- Prove2me | solution 1 for BOLDSelect.Balance.bold_poisson_freeze_pathwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:56:33.236983+00:00
-- url     : https://prove2.me/submissions/2e77b016-cef3-439b-81b5-93b549aed20f

import Theorems.hex_4a.hex_dc.Thm_BOLDSelect_Balance_bold_poisson_never_resamples_zero_mean

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

section family

variable {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
  (hFam : ∀ x θ, Fam x θ =
    if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
include hFam

lemma pf_rateI_pos (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateI Fam x u θ = ((u * Real.log (u / θ) - u + θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x u θ hθ, if_pos hu]

lemma pp_rateE_ne_top (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) : rateE Fam x u θ ≠ ⊤ := by
  unfold rateE
  rw [pf_rateI_pos Fam hFam x u θ hu hθ]
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _)]
  exact ENNReal.ofReal_ne_top

lemma pf_rateI_zero (x : Fin M) (θ : ℝ) (hθ : 0 < θ) :
    rateI Fam x 0 θ = ((θ : ℝ) : EReal) := by
  rw [rateI_poisson Fam hFam x 0 θ hθ, if_neg (lt_irrefl 0), if_pos rfl]

lemma pf_rateI_top_θ (x : Fin M) (u θ : ℝ) (hθ : θ ≤ 0) (hne : u ≠ θ) :
    rateI Fam x u θ = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (not_lt.2 hθ)]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  refine lt_of_lt_of_le ?_ (le_iSup _ ((|y| + 1) / (u - θ)))
  rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  have hd : u - θ ≠ 0 := sub_ne_zero.2 hne
  have : (|y| + 1) / (u - θ) * u - (|y| + 1) / (u - θ) * θ = |y| + 1 := by
    field_simp
  rw [this]; linarith [le_abs_self y]

lemma pz_rateE_top (x : Fin M) (u : ℝ) (hu : 0 < u) : rateE Fam x u 0 = ⊤ := by
  unfold rateE
  rw [pf_rateI_top_θ Fam hFam x u 0 le_rfl hu.ne']
  rfl

lemma pz_rateE_zero (x : Fin M) : rateE Fam x 0 0 = 0 := by
  unfold rateE rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [hFam, if_neg (lt_irrefl 0)]
  simp [lintegral_dirac' _ (by fun_prop : Measurable fun ω : ℝ => ENNReal.ofReal (Real.exp (0 * id ω)))]

lemma pz_rateE_pos (x : Fin M) (t : ℝ) (ht : 0 < t) : rateE Fam x 0 t ≠ 0 := by
  unfold rateE
  rw [pf_rateI_zero Fam hFam x t ht]
  intro h
  rw [EReal.toENNReal_eq_zero_iff] at h
  have : t ≤ 0 := by exact_mod_cast h
  linarith

lemma pf_rateD (x : Fin M) (u θ : ℝ) (hu : 0 < u) (hθ : 0 < θ) :
    rateD Fam x u θ = Real.log (u / θ) := by
  have hloc : (fun v => (rateI Fam x v θ).toReal) =ᶠ[𝓝 u]
      fun v => v * (Real.log v - Real.log θ) - v + θ := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [pf_rateI_pos Fam hFam x v θ hv hθ, EReal.toReal_coe, Real.log_div hv.ne' hθ.ne']
  unfold rateD
  rw [hloc.deriv_eq]
  have hd : HasDerivAt (fun v => v * (Real.log v - Real.log θ) - v + θ)
      (1 * (Real.log u - Real.log θ) + u * u⁻¹ - 1) u := by
    have h1 : HasDerivAt (fun v => Real.log v - Real.log θ) u⁻¹ u :=
      (Real.hasDerivAt_log hu.ne').sub_const _
    exact (((hasDerivAt_id u).mul h1).sub (hasDerivAt_id u)).add_const θ
  rw [hd.deriv, Real.log_div hu.ne' hθ.ne', mul_inv_cancel₀ hu.ne']
  ring

end family

lemma pp_root_pos {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b y : Fin M) (hb : 0 < θ b) (hy : 0 < θ y) : 0 < root Fam N θ b y := by
  classical
  unfold root
  split_ifs with h
  · have hm : h.choose ∈ uIcc (θ b) (θ y) := h.choose_spec.1
    generalize h.choose = r at hm ⊢
    rcases le_total (θ b) (θ y) with hl | hl
    · rw [uIcc_of_le hl] at hm; linarith [hm.1]
    · rw [uIcc_of_ge hl] at hm; linarith [hm.1]
  · exact hb

lemma bz_root_nonneg {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (N : Fin M → ℕ) (θ : Fin M → ℝ)
    (b z : Fin M) (hb : 0 < θ b) (hz : θ z = 0) : 0 ≤ root Fam N θ b z := by
  classical
  unfold root
  split_ifs with h
  · have hm' : h.choose ∈ uIcc (θ b) (θ z) := h.choose_spec.1
    generalize h.choose = r at hm' ⊢
    rw [hz, uIcc_of_ge hb.le] at hm'
    exact hm'.1
  · exact hb.le

lemma pp_sampleCount_succ {M : ℕ} (xs : ℕ → Fin M) (n : ℕ) (x : Fin M) :
    sampleCount xs (n + 1) x = sampleCount xs n x + if xs n = x then 1 else 0 := by
  unfold sampleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma pp_mean_pos {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (y : Fin M)
    (hθ0 : 0 < θ0 y) (hw : ∀ k, 0 ≤ w y k) (hw0 : 0 < w y 0) (n : ℕ) :
    0 < sampleMean θ0 w xs n y := by
  unfold sampleMean
  split_ifs with h
  · exact hθ0
  · have hN : 0 < sampleCount xs n y := Nat.pos_of_ne_zero h
    have hs : w y 0 ≤ ∑ k ∈ Finset.range (sampleCount xs n y), w y k :=
      Finset.single_le_sum (f := fun k => w y k) (fun k _ => hw k) (Finset.mem_range.2 hN)
    exact div_pos (by linarith) (by exact_mod_cast hN)

lemma pp_mean_one {M : ℕ} (θ0 : Fin M → ℝ) (w : Fin M → ℕ → ℝ) (xs : ℕ → Fin M) (z : Fin M)
    (n : ℕ) (h : sampleCount xs n z = 1) : sampleMean θ0 w xs n z = w z 0 := by
  unfold sampleMean; rw [h]; simp

/-- Pathwise freeze for Poisson BOLD: if all observations are nonnegative, every initial mean
is positive, the first observation of `z` is `0` and the first observation of every other
alternative is positive, then `z` is sampled at most once. -/
lemma pp_freeze {M : ℕ} (hM : 2 < M) (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) (z : Fin M) (hz : w z 0 = 0)
    (hy : ∀ y, y ≠ z → 0 < w y 0) : ∀ n, sampleCount xs n z ≤ 1 := by
  classical
  have hpos : ∀ n y, y ≠ z → 0 < sampleMean θ0 w xs n y := fun n y hyz =>
    pp_mean_pos θ0 w xs y (hθ0 y) (hw y) (hy y hyz) n
  -- a third alternative besides any two
  have hthird : ∀ b : Fin M, ∃ y, y ≠ b ∧ y ≠ z := by
    intro b
    have hc : 0 < ((Finset.univ.erase b).erase z).card := by
      have h1 := Finset.pred_card_le_card_erase (s := Finset.univ.erase b) (a := z)
      have h2 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset (Fin M))) (a := b)
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    exact ⟨y, hy.2, hy.1⟩
  intro n
  induction n with
  | zero => simp [sampleCount]
  | succ n ih =>
    rw [pp_sampleCount_succ]
    rcases Nat.lt_or_ge (sampleCount xs n z) 1 with h0 | h1
    · split_ifs <;> omega
    have hN1 : sampleCount xs n z = 1 := le_antisymm ih h1
    have hθz : sampleMean θ0 w xs n z = 0 := by rw [pp_mean_one θ0 w xs z n hN1, hz]
    have hne : xs n ≠ z := by
      have hc := hxs n
      -- `z` is not a current best
      obtain ⟨y0, hy0, -⟩ := hthird z
      have hzarg : z ∉ argmaxSet (sampleMean θ0 w xs n) := by
        intro hm
        simp only [argmaxSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        have := hm y0
        rw [hθz] at this
        linarith [hpos n y0 hy0]
      by_cases hcard : (argmaxSet (sampleMean θ0 w xs n)).card = 1
      · obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hcard
        have hbz : z ≠ b := by
          intro h; apply hzarg; rw [hb, h]; exact Finset.mem_singleton_self _
        obtain ⟨y, hyb, hyz⟩ := hthird b
        have hθb := hpos n b (Ne.symm hbz)
        have hθy := hpos n y hyz
        have hfin : gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y ≠ ⊤ := by
          have hr := pp_root_pos Fam (sampleCount xs n) (sampleMean θ0 w xs n) b y hθb hθy
          unfold gammaRate
          exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (pp_rateE_ne_top Fam hFam b _ _ hr hθb), ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (pp_rateE_ne_top Fam hFam y _ _ hr hθy)⟩
        exact bold_poisson_never_resamples_zero_mean Fam hFam (sampleCount xs n)
          (sampleMean θ0 w xs n) b z y hb hθb hbz hθz (by omega) hyb hfin (xs n) hc
      · intro hxz
        exact hzarg (hxz ▸ (hc.1 hcard).1)
    rw [if_neg hne]; omega

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (hM : 2 < M) (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, 0 < θ0 x) (w : Fin M → ℕ → ℝ) (hw : ∀ x k, 0 ≤ w x k)
    (xs : ℕ → Fin M) (hxs : IsBOLD Fam θ0 w xs) (z : Fin M) (hz : w z 0 = 0)
    (hy : ∀ y, y ≠ z → 0 < w y 0) : ∀ n, sampleCount xs n z ≤ 1 := by
  exact pp_freeze hM Fam hFam θ0 hθ0 w hw xs hxs z hz hy
