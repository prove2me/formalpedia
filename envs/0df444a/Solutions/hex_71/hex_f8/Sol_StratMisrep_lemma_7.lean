-- Prove2me | solution 1 for StratMisrep.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T06:51:42.95551+00:00
-- url     : https://prove2.me/submissions/71dac2a4-5a0f-4d22-a84d-0823b956340b

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
import Theorems.hex_a0.hex_e8.Thm_StratMisrep_theorem_1

open StratMisrep
open MeasureTheory

private lemma cdf_eq_intervalIntegral_7 (D : CHMSPricing.SpmMatroid.ValueDist)
    {θ : ℝ} (hθ : θ ∈ Set.Icc D.lo D.hi) :
    D.cdf θ = ∫ x in D.lo..θ, D.f x := by
  have hle : D.lo ≤ θ := hθ.1
  have hhi : θ ≤ D.hi := hθ.2
  have hlaw : D.law (Set.Iic θ) =
      ∫⁻ x in Set.Icc D.lo θ, ENNReal.ofReal (D.f x) := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ measurableSet_Iic]
    rw [Measure.restrict_restrict measurableSet_Iic]
    have hinter : Set.Iic θ ∩ Set.Icc D.lo D.hi = Set.Icc D.lo θ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨hx1, hx2, _⟩ => ⟨hx2, hx1⟩, fun ⟨hx1, hx2⟩ => ⟨hx2, hx1, hx2.trans hhi⟩⟩
    rw [hinter]
  have hint_icc : IntegrableOn D.f (Set.Icc D.lo θ) volume := by
    have hI : IntegrableOn D.f (Set.Ioc D.lo θ) volume :=
      (D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨hle, hhi⟩)))).1
    exact hI.congr_set_ae Ioc_ae_eq_Icc.symm
  have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc D.lo θ)), 0 ≤ D.f x := by
    refine ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => ?_)
    exact (D.f_pos x ⟨hx.1, hx.2.trans hhi⟩).le
  have htoReal : (∫⁻ x in Set.Icc D.lo θ, ENNReal.ofReal (D.f x)).toReal =
      ∫ x in Set.Icc D.lo θ, D.f x :=
    (integral_eq_lintegral_of_nonneg_ae hnn hint_icc.aestronglyMeasurable).symm
  rw [CHMSPricing.SpmMatroid.ValueDist.cdf, hlaw, htoReal]
  rw [intervalIntegral.integral_of_le hle]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

private lemma cdf_strictMonoOn_7 (D : CHMSPricing.SpmMatroid.ValueDist) :
    StrictMonoOn D.cdf (Set.Icc D.lo D.hi) := by
  intro x hx y hy hxy
  rw [cdf_eq_intervalIntegral_7 D hx, cdf_eq_intervalIntegral_7 D hy]
  have h1 : IntervalIntegrable D.f volume D.lo x :=
    D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl hx)))
  have h2 : IntervalIntegrable D.f volume x y :=
    D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl hx)) (Set.mem_uIcc.mpr (Or.inl hy)))
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  have hpos : 0 < ∫ t in x..y, D.f t := by
    rw [intervalIntegral.integral_of_le hxy.le]
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Set.Ioc x y ⊆ Function.support D.f ∩ Set.Ioc x y := fun t ht =>
        ⟨ne_of_gt (D.f_pos t ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩), ht⟩
      have hmeas_pos : (0 : ENNReal) < volume (Set.Ioc x y) := by
        rw [Real.volume_Ioc]
        exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)
      exact hmeas_pos.trans_le (measure_mono hsub)
    · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
      exact (D.f_pos t ⟨hx.1.trans ht.1.le, ht.2.trans hy.2⟩).le
    · exact h2.1
  linarith

private lemma QE_poly_hasDerivAt (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n - 2) (p : ℝ) :
    HasDerivAt
      (fun x => ∑ j ∈ Finset.range (m + 1),
        ((n - 1).choose j : ℝ) * (1 - x) ^ j * x ^ (n - 1 - j))
      (((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) * (1 - p) ^ m * p ^ (n - 2 - m)) p := by
  induction m with
  | zero =>
    have hp := hasDerivAt_pow (n - 1) p
    rw [show n - 1 - 1 = n - 2 by omega] at hp
    have hfun : (fun x : ℝ => ∑ j ∈ Finset.range 1,
        ((n - 1).choose j : ℝ) * (1 - x) ^ j * x ^ (n - 1 - j)) = fun x : ℝ => x ^ (n - 1) := by
      ext x; simp
    rw [hfun]
    refine hp.congr_deriv ?_
    simp
  | succ m ih =>
    have hm1 : m ≤ n - 2 := by omega
    have hih := ih hm1
    have hterm : HasDerivAt
        (fun x => ((n - 1).choose (m + 1) : ℝ) * (1 - x) ^ (m + 1) * x ^ (n - 1 - (m + 1)))
        (((n - 1 : ℕ) : ℝ) * ((n - 2).choose (m + 1) : ℝ) * (1 - p) ^ (m + 1) * p ^ (n - 2 - (m + 1)) -
          ((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) * (1 - p) ^ m * p ^ (n - 2 - m)) p := by
      have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
        simpa using (hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)
      have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (1 - p) ^ m * (-1)) p := by
        have h1' := hsub.fun_pow (m + 1)
        rwa [Nat.add_sub_cancel] at h1'
      have h2 : HasDerivAt (fun x : ℝ => x ^ (n - 1 - (m + 1)))
          (((n - 1 - (m + 1) : ℕ) : ℝ) * p ^ (n - 1 - (m + 1) - 1)) p :=
        hasDerivAt_pow (n - 1 - (m + 1)) p
      have hmul := (h1.const_mul (((n - 1).choose (m + 1) : ℝ))).fun_mul h2
      have hc1 : ((n - 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) =
          ((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq (n - 2) m
        have hne : n - 2 + 1 = n - 1 := by omega
        rw [hne] at hnat
        exact_mod_cast hnat.symm
      have hc2 : ((n - 1).choose (m + 1) : ℝ) * ((n - 1 - (m + 1) : ℕ) : ℝ) =
          ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (m + 1) : ℝ) := by
        have hnat : (n - 1).choose (m + 1) * (n - 1 - (m + 1)) = (n - 1) * (n - 2).choose (m + 1) := by
          apply Nat.mul_right_cancel (Nat.succ_pos m)
          have hA : (n - 1).choose (m + 1) * (m + 1) = (n - 1) * (n - 2).choose m := by
            have h := Nat.add_one_mul_choose_eq (n - 2) m
            rw [show n - 2 + 1 = n - 1 by omega] at h
            exact h.symm
          have hB := Nat.choose_succ_right_eq (n - 2) m
          calc (n - 1).choose (m + 1) * (n - 1 - (m + 1)) * (m + 1)
              = ((n - 1).choose (m + 1) * (m + 1)) * (n - 2 - m) := by
                  rw [show n - 1 - (m + 1) = n - 2 - m by omega]; ring
            _ = (n - 1) * ((n - 2).choose m * (n - 2 - m)) := by rw [hA]; ring
            _ = (n - 1) * ((n - 2).choose (m + 1) * (m + 1)) := by rw [← hB]
            _ = (n - 1) * (n - 2).choose (m + 1) * (m + 1) := by ring
        exact_mod_cast hnat
      have hsub_pow : n - 1 - (m + 1) = (n - 2 - (m + 1)) + 1 := by omega
      have hsub_pow2 : n - 1 - (m + 1) - 1 = n - 2 - (m + 1) := by omega
      have hsub_m : n - 2 - m = (n - 2 - (m + 1)) + 1 := by omega
      refine hmul.congr_deriv ?_
      rw [hsub_pow2]
      calc ((n - 1).choose (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * (1 - p) ^ m * (-1)) * p ^ (n - 1 - (m + 1)) +
            ((n - 1).choose (m + 1) : ℝ) * (1 - p) ^ (m + 1) *
              (((n - 1 - (m + 1) : ℕ) : ℝ) * p ^ (n - 2 - (m + 1)))
          = ((n - 1).choose (m + 1) : ℝ) * ((n - 1 - (m + 1) : ℕ) : ℝ) * (1 - p) ^ (m + 1) * p ^ (n - 2 - (m + 1)) -
            ((n - 1).choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) * (1 - p) ^ m * p ^ ((n - 2 - (m + 1)) + 1) := by
              rw [hsub_pow, pow_succ]; ring
        _ = ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (m + 1) : ℝ) * (1 - p) ^ (m + 1) * p ^ (n - 2 - (m + 1)) -
            ((n - 1 : ℕ) : ℝ) * ((n - 2).choose m : ℝ) * (1 - p) ^ m * p ^ (n - 2 - m) := by
              rw [hc1, hc2, hsub_m]
    have hsum_eq : (fun x : ℝ => ∑ j ∈ Finset.range (m + 1 + 1),
        ((n - 1).choose j : ℝ) * (1 - x) ^ j * x ^ (n - 1 - j)) =
        fun x : ℝ => (∑ j ∈ Finset.range (m + 1),
          ((n - 1).choose j : ℝ) * (1 - x) ^ j * x ^ (n - 1 - j)) +
          ((n - 1).choose (m + 1) : ℝ) * (1 - x) ^ (m + 1) * x ^ (n - 1 - (m + 1)) := by
      ext x; rw [Finset.sum_range_succ]
    rw [hsum_eq]
    refine (hih.fun_add hterm).congr_deriv ?_
    ring

private lemma QE_strictMonoOn_7 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k < n) :
    StrictMonoOn (QE D n k) (Set.Icc D.lo D.hi) := by
  have hn2 : 2 ≤ n := by omega
  have hkm : k - 1 ≤ n - 2 := by omega
  let P : ℝ → ℝ := fun x => ∑ j ∈ Finset.range ((k - 1) + 1),
    ((n - 1).choose j : ℝ) * (1 - x) ^ j * x ^ (n - 1 - j)
  have hP_strict : StrictMonoOn P (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
    · exact continuousOn_finset_sum _ fun j _ =>
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow j)).mul
          (continuousOn_id.pow _))
    · intro p hp
      rw [interior_Icc] at hp
      have hd := QE_poly_hasDerivAt n (k - 1) hn2 hkm p
      rw [hd.deriv]
      have hch_pos : 0 < ((n - 2).choose (k - 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos hkm
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < n - 1)
      have h1p : 0 < (1 - p) ^ (k - 1) := pow_pos (sub_pos.mpr hp.2) _
      have hp0 : 0 < p ^ (n - 2 - (k - 1)) := pow_pos hp.1 _
      positivity
  have hcdf_range : ∀ θ ∈ Set.Icc D.lo D.hi, D.cdf θ ∈ Set.Icc (0 : ℝ) 1 := by
    intro θ hθ
    rw [cdf_eq_intervalIntegral_7 D hθ]
    have h1 : IntervalIntegrable D.f volume D.lo θ :=
      D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl hθ)))
    have h2 : IntervalIntegrable D.f volume θ D.hi :=
      D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl hθ)) Set.right_mem_uIcc)
    have h0 : 0 ≤ ∫ x in D.lo..θ, D.f x :=
      intervalIntegral.integral_nonneg hθ.1 (fun x hx => (D.f_pos x ⟨hx.1, hx.2.trans hθ.2⟩).le)
    have h3 : 0 ≤ ∫ x in θ..D.hi, D.f x :=
      intervalIntegral.integral_nonneg hθ.2 (fun x hx => (D.f_pos x ⟨hθ.1.trans hx.1, hx.2⟩).le)
    have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [D.f_integral] at hsum
    exact ⟨h0, by linarith⟩
  have hcdf_strict := cdf_strictMonoOn_7 D
  intro x hx y hy hxy
  have hkeq : (k - 1) + 1 = k := by omega
  have hQx : QE D n k x = P (D.cdf x) := by simp [QE, P, hkeq]
  have hQy : QE D n k y = P (D.cdf y) := by simp [QE, P, hkeq]
  rw [hQx, hQy]
  exact hP_strict (hcdf_range x hx) (hcdf_range y hy) (hcdf_strict hx hy hxy)

private lemma const_on_Ioo_of_rightDeriv_zero (U : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hcont : ContinuousOn U (Set.Icc a b))
    (hmono : MonotoneOn U (Set.Icc a b))
    (hderiv : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt U 0 (Set.Ici θ) θ) :
    ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, U x = U y := by
  have hle : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, x ≤ y → U y ≤ U x := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hε_bound : ∀ ε > 0, U y - U x ≤ ε * (y - x) := by
        intro ε hε
        let S : Set ℝ := { t ∈ Set.Icc x y | U t - U x ≤ ε * (t - x) }
        have hS_closed : IsClosed S := by
          have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1.le hy.2.le
          have hcont_xy : ContinuousOn (fun t => U t - U x - ε * (t - x)) (Set.Icc x y) :=
            ((hcont.mono hsub).sub continuousOn_const).sub
              (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
          have hpre : S = Set.Icc x y ∩ (fun t => U t - U x - ε * (t - x)) ⁻¹' Set.Iic 0 := by
            ext t; simp [S, sub_nonpos]
          rw [hpre]
          exact hcont_xy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        have hxS : x ∈ S := ⟨⟨le_rfl, hlt.le⟩, by simp⟩
        have hS_ne : S.Nonempty := ⟨x, hxS⟩
        have hS_bdd : BddAbove S := ⟨y, fun t ht => ht.1.2⟩
        let s := sSup S
        have hsS : s ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
        have hs_eq : s = y := by
          by_contra hne
          have hs_lt : s < y := lt_of_le_of_ne hsS.1.2 hne
          have hs_ioo : s ∈ Set.Ioo a b := ⟨hx.1.trans_le hsS.1.1, hs_lt.trans hy.2⟩
          have hd := hderiv s hs_ioo
          rw [hasDerivWithinAt_iff_tendsto_slope] at hd
          have hev : { t | dist (slope U s t) 0 < ε } ∈ nhdsWithin s (Set.Ici s \ {s}) :=
            hd.eventually (Metric.ball_mem_nhds 0 hε)
          rw [Metric.mem_nhdsWithin_iff] at hev
          obtain ⟨δ, hδ_pos, hδ_sub⟩ := hev
          let t := min y (s + δ / 2)
          have hst : s < t := lt_min hs_lt (by linarith)
          have hty : t ≤ y := min_le_left _ _
          have ht_mem : t ∈ Metric.ball s δ ∩ (Set.Ici s \ {s}) := by
            refine ⟨?_, ⟨hst.le, hst.ne'⟩⟩
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hst)]
            linarith [min_le_right y (s + δ / 2)]
          have hslope : dist (slope U s t) 0 < ε := hδ_sub ht_mem
          rw [Real.dist_eq, sub_zero, slope_def_field, abs_lt] at hslope
          have hUt : U t - U s ≤ ε * (t - s) :=
            ((div_lt_iff₀ (sub_pos.mpr hst)).mp hslope.2).le
          have htS : t ∈ S := ⟨⟨hsS.1.1.trans hst.le, hty⟩, by linarith [hsS.2]⟩
          have hle_s : t ≤ s := le_csSup hS_bdd htS
          linarith
        rw [← hs_eq]
        exact hsS.2
      by_contra hgt
      push_neg at hgt
      have hpos : 0 < (U y - U x) / (2 * (y - x)) := div_pos (sub_pos.mpr hgt) (by linarith)
      have hb := hε_bound _ hpos
      have : ((U y - U x) / (2 * (y - x))) * (y - x) = (U y - U x) / 2 := by
        field_simp
      linarith
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact le_antisymm (hmono (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy)
      (hle x hx y hy hxy)
  · exact le_antisymm (hle y hy x hx hyx)
      (hmono (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hx) hyx)

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    ¬ ∃ a b : ℝ, D.lo ≤ a ∧ a < b ∧ b ≤ D.hi ∧
      ∀ θ ∈ Set.Ioo a b, Q θ = U θ ∧ HasDerivWithinAt U 0 (Set.Ici θ) θ := by
  rintro ⟨a, b, ha, hab, hb, hcase⟩
  obtain ⟨_, hthm⟩ := StratMisrep.theorem_1 D n k η α hk hkn hη hα
  obtain ⟨I, hI_count, hI_sub, _, hI_reg, hI_cov⟩ := hthm Q U hopt
  -- U is continuous and monotone on [D.lo, D.hi]
  rcases hopt.1 with ⟨_, _, _, hIC⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, _⟩
  have hU_mono : MonotoneOn U (Set.Icc D.lo D.hi) := fun x hx y hy hxy =>
    sub_nonneg.mp (hU_lip x hx y hy hxy).1
  have hU_cont : ContinuousOn U (Set.Icc D.lo D.hi) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / η, div_pos hε hη, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · obtain ⟨h0, h1⟩ := hU_lip x hx y hy hle
      have hxy' : y - x < ε / η := (abs_lt.mp hxy).2
      rw [abs_of_nonneg h0]
      calc U y - U x ≤ η * (y - x) := h1
        _ < η * (ε / η) := mul_lt_mul_of_pos_left hxy' hη
        _ = ε := mul_div_cancel₀ ε hη.ne'
    · obtain ⟨h0, h1⟩ := hU_lip y hy x hx hle
      have hxy' : x - y < ε / η := by linarith [(abs_lt.mp hxy).1]
      rw [abs_sub_comm, abs_of_nonneg h0]
      calc U x - U y ≤ η * (x - y) := h1
        _ < η * (ε / η) := mul_lt_mul_of_pos_left hxy' hη
        _ = ε := mul_div_cancel₀ ε hη.ne'
  -- U = QE on (a, b) outside countable endpoints
  let E : Set ℝ := (fun p : ℝ × ℝ => p.1) '' I ∪ (fun p : ℝ × ℝ => p.2) '' I
  have hE_count : E.Countable := (hI_count.image _).union (hI_count.image _)
  have hU_eq_QE_dense : ∀ θ ∈ Set.Ioo a b \ E, U θ = QE D n k θ := by
    intro θ ⟨hθ_ab, hθ_nE⟩
    have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨ha.trans hθ_ab.1.le, hθ_ab.2.le.trans hb⟩
    rcases hI_cov θ hθ_icc with ⟨p, hp, hθ_p⟩ | ⟨p, hp, rfl | rfl⟩ | ⟨_, hU_QE, _⟩
    · rcases hI_reg p hp with ⟨hNT, _, _⟩ | ⟨_, hNE, _⟩ | ⟨_, _, hEff⟩
      · exact (hNT θ hθ_p).2.1
      · exfalso
        have hd0 := (hcase θ hθ_ab).2
        have hdη := (hNE.1 θ hθ_p).2
        have h0eqη : (0 : ℝ) = η := by
          simpa using congr_arg (fun L : ℝ →L[ℝ] ℝ => L 1) ((uniqueDiffWithinAt_Ici θ).eq hd0 hdη)
        linarith
      · exfalso
        have hlt := (hEff θ hθ_p).2.1
        have hq := (hEff θ hθ_p).1
        have heq := (hcase θ hθ_ab).1
        linarith
    · exact absurd ⟨p, hp, rfl⟩ (fun h => hθ_nE (Or.inl h))
    · exact absurd ⟨p, hp, rfl⟩ (fun h => hθ_nE (Or.inr h))
    · exact hU_QE
  have hpair : ∃ x y : ℝ, x ∈ Set.Ioo a b \ E ∧ y ∈ Set.Ioo a b \ E ∧ x < y := by
    have h1 : (Set.Ioo a ((a + b) / 2) \ E).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hcnt : (Set.Ioo a ((a + b) / 2)).Countable := hE_count.mono hempty
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by linarith)] at hcnt
      exact absurd hcnt Cardinal.aleph0_lt_continuum.not_ge
    have h2 : (Set.Ioo ((a + b) / 2) b \ E).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
      have hcnt : (Set.Ioo ((a + b) / 2) b).Countable := hE_count.mono hempty
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by linarith)] at hcnt
      exact absurd hcnt Cardinal.aleph0_lt_continuum.not_ge
    obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    exact ⟨x, y, ⟨⟨hx.1.1, hx.1.2.trans (by linarith)⟩, hx.2⟩,
      ⟨⟨(by linarith : a < (a + b) / 2).trans hy.1.1, hy.1.2⟩, hy.2⟩,
      hx.1.2.trans hy.1.1⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := hpair
  have hU_eq : U x = U y := const_on_Ioo_of_rightDeriv_zero U a b hab
    (hU_cont.mono (Set.Icc_subset_Icc ha hb))
    (hU_mono.mono (Set.Icc_subset_Icc ha hb))
    (fun θ hθ => (hcase θ hθ).2) x hx.1 y hy.1
  have hQ_eq : QE D n k x = QE D n k y := by
    rw [← hU_eq_QE_dense x hx, ← hU_eq_QE_dense y hy, hU_eq]
  have hQ_lt : QE D n k x < QE D n k y :=
    QE_strictMonoOn_7 D n k hk hkn ⟨ha.trans hx.1.1.le, hx.1.2.le.trans hb⟩
      ⟨ha.trans hy.1.1.le, hy.1.2.le.trans hb⟩ hxy
  linarith
