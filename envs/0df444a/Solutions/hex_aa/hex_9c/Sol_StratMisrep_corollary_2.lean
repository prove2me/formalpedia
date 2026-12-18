-- Prove2me | solution 1 for StratMisrep.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T08:35:59.108013+00:00
-- url     : https://prove2.me/submissions/0e82ee51-102c-46d7-ab72-0f1b3d4b0414

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program

open StratMisrep
open MeasureTheory

private lemma cdf_eq_intervalIntegral_6 (D : CHMSPricing.SpmMatroid.ValueDist)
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

private lemma cdf_strictMonoOn_6 (D : CHMSPricing.SpmMatroid.ValueDist) :
    StrictMonoOn D.cdf (Set.Icc D.lo D.hi) := by
  intro x hx y hy hxy
  rw [cdf_eq_intervalIntegral_6 D hx, cdf_eq_intervalIntegral_6 D hy]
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

private lemma law_props_6 (D : CHMSPricing.SpmMatroid.ValueDist) :
    D.law Set.univ = 1 ∧
      D.law (Set.Icc D.lo D.hi)ᶜ = 0 ∧
      (∀ E : Set ℝ, E.Countable → D.law E = 0) ∧
      (∀ a b : ℝ, D.lo ≤ a → a < b → b ≤ D.hi → 0 < D.law (Set.Ioo a b)) := by
  have hlaw_univ : D.law Set.univ = 1 := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    have hI : IntegrableOn D.f (Set.Icc D.lo D.hi) volume :=
      D.f_intervalIntegrable.1.congr_set_ae Ioc_ae_eq_Icc.symm
    have hnn : ∀ᵐ x ∂(volume.restrict (Set.Icc D.lo D.hi)), 0 ≤ D.f x :=
      ae_restrict_of_forall_mem measurableSet_Icc (fun x hx => (D.f_pos x hx).le)
    have hlint : ∫⁻ x in Set.Icc D.lo D.hi, ENNReal.ofReal (D.f x) =
        ENNReal.ofReal (∫ x in Set.Icc D.lo D.hi, D.f x) :=
      (ofReal_integral_eq_lintegral_ofReal hI hnn).symm
    have hint_eq : ∫ x in Set.Icc D.lo D.hi, D.f x = 1 := by
      rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le D.lo_lt_hi.le]
      exact D.f_integral
    rw [hlint, hint_eq, ENNReal.ofReal_one]
  have hcompl : D.law (Set.Icc D.lo D.hi)ᶜ = 0 := by
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ measurableSet_Icc.compl,
      Measure.restrict_restrict measurableSet_Icc.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hcount : ∀ E : Set ℝ, E.Countable → D.law E = 0 := by
    intro E hE
    have hm : MeasurableSet E := hE.measurableSet
    rw [CHMSPricing.SpmMatroid.ValueDist.law, withDensity_apply _ hm,
      Measure.restrict_restrict hm]
    have hvol : volume (E ∩ Set.Icc D.lo D.hi) = 0 :=
      measure_mono_null Set.inter_subset_left (hE.measure_zero volume)
    rw [Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]
  have hpos_oo : ∀ a b : ℝ, D.lo ≤ a → a < b → b ≤ D.hi → 0 < D.law (Set.Ioo a b) := by
    intro a b ha hab hb
    have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
    have hcdf_lt : D.cdf a < D.cdf b :=
      cdf_strictMonoOn_6 D ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
    have hle_b : D.law (Set.Iic b) ≠ ⊤ := measure_ne_top D.law _
    have hle_a : D.law (Set.Iic a) ≠ ⊤ := measure_ne_top D.law _
    have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab.le
    have hdiff_eq : D.law (Set.Ioc a b) = D.law (Set.Iic b) - D.law (Set.Iic a) := by
      rw [show Set.Ioc a b = Set.Iic b \ Set.Iic a by ext x; simp [Set.mem_Ioc]]
      exact measure_sdiff hsub measurableSet_Iic.nullMeasurableSet hle_a
    have h_ioc_pos : 0 < D.law (Set.Ioc a b) := by
      rw [hdiff_eq, tsub_pos_iff_lt]
      have hreal : (D.law (Set.Iic a)).toReal < (D.law (Set.Iic b)).toReal := hcdf_lt
      exact (ENNReal.toReal_lt_toReal hle_a hle_b).mp hreal
    have h_b0 : D.law {b} = 0 := hcount {b} (Set.countable_singleton b)
    have h_split : D.law (Set.Ioc a b) = D.law (Set.Ioo a b) + D.law {b} := by
      have hunion : Set.Ioc a b = Set.Ioo a b ∪ {b} := by
        ext x; simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inr rfl
          · exact Or.inl ⟨h1, hlt⟩
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, h2.le⟩
          · exact ⟨hab, le_rfl⟩
      rw [hunion, measure_union]
      · simp
      · exact measurableSet_singleton b
    rw [h_b0, add_zero] at h_split
    rwa [← h_split]
  exact ⟨hlaw_univ, hcompl, hcount, hpos_oo⟩

private lemma cdf_continuousOn_6 (D : CHMSPricing.SpmMatroid.ValueDist) :
    ContinuousOn D.cdf (Set.Icc D.lo D.hi) := by
  have hint_uicc : IntegrableOn D.f (Set.uIcc D.lo D.hi) volume := by
    rw [Set.uIcc_of_le D.lo_lt_hi.le]
    exact D.f_intervalIntegrable.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hcont_prim : ContinuousOn (fun x => ∫ t in D.lo..x, D.f t) (Set.Icc D.lo D.hi) := by
    simpa [Set.uIcc_of_le D.lo_lt_hi.le] using
      intervalIntegral.continuousOn_primitive_interval hint_uicc
  exact hcont_prim.congr (fun θ hθ => cdf_eq_intervalIntegral_6 D hθ)

private lemma QE_poly_hasDerivAt_6 (n m : ℕ) (hn : 2 ≤ n) (hm : m ≤ n - 2) (p : ℝ) :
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

private lemma QE_props_6 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k < n) :
    ContinuousOn (QE D n k) (Set.Icc D.lo D.hi) ∧
      (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ QE D n k θ ∧ QE D n k θ ≤ 1) ∧
      QE D n k D.lo = 0 ∧ QE D n k D.hi = 1 ∧
      StrictMonoOn (QE D n k) (Set.Icc D.lo D.hi) := by
  have hcont_cdf := cdf_continuousOn_6 D
  have hcont_QE : ContinuousOn (QE D n k) (Set.Icc D.lo D.hi) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (continuousOn_const.mul ((continuousOn_const.sub hcont_cdf).pow j)).mul
      (hcont_cdf.pow (n - 1 - j))
  have hcdf_lo : D.cdf D.lo = 0 := by
    rw [cdf_eq_intervalIntegral_6 D (Set.left_mem_Icc.mpr D.lo_lt_hi.le),
      intervalIntegral.integral_same]
  have hcdf_hi : D.cdf D.hi = 1 := by
    rw [cdf_eq_intervalIntegral_6 D (Set.right_mem_Icc.mpr D.lo_lt_hi.le), D.f_integral]
  have hQE_lo : QE D n k D.lo = 0 := by
    simp only [QE, hcdf_lo]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hpos : n - 1 - j ≠ 0 := by omega
    simp [zero_pow hpos]
  have hQE_hi : QE D n k D.hi = 1 := by
    simp only [QE, hcdf_hi]
    have hmem0 : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hmem0]
    have h0 : ((n - 1).choose 0 : ℝ) * (1 - 1) ^ 0 * 1 ^ (n - 1 - 0) = 1 := by simp
    have hrest : ∑ j ∈ (Finset.range k).erase 0,
        ((n - 1).choose j : ℝ) * (1 - 1) ^ j * 1 ^ (n - 1 - j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
      simp [sub_self, zero_pow hj0]
    linarith
  have hcdf_b : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ D.cdf θ ∧ D.cdf θ ≤ 1 := by
    rcases law_props_6 D with ⟨hlaw_univ, _⟩
    have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
    intro θ _
    exact ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono (by simp)
      (measure_mono (Set.subset_univ _))).trans_eq (by simp)⟩
  have hQE_b : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ QE D n k θ ∧ QE D n k θ ≤ 1 := by
    intro θ hθ
    obtain ⟨h0, h1⟩ := hcdf_b θ hθ
    constructor
    · refine Finset.sum_nonneg fun j _ => ?_
      have : 0 ≤ 1 - D.cdf θ := sub_nonneg.mpr h1
      positivity
    · have hsum_all : (∑ j ∈ Finset.range n,
          ((n - 1).choose j : ℝ) * (1 - D.cdf θ) ^ j * D.cdf θ ^ (n - 1 - j)) = 1 := by
        have hbin := add_pow (1 - D.cdf θ) (D.cdf θ) (n - 1)
        rw [show (1 - D.cdf θ) + D.cdf θ = 1 by ring, one_pow] at hbin
        calc ∑ j ∈ Finset.range n,
              ((n - 1).choose j : ℝ) * (1 - D.cdf θ) ^ j * D.cdf θ ^ (n - 1 - j)
            = ∑ j ∈ Finset.range (n - 1 + 1),
              (1 - D.cdf θ) ^ j * D.cdf θ ^ (n - 1 - j) * ((n - 1).choose j : ℝ) := by
              rw [show n - 1 + 1 = n by omega]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
          _ = 1 := hbin.symm
      rw [← hsum_all, QE]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn.le) ?_
      intro j _ _
      have : 0 ≤ 1 - D.cdf θ := sub_nonneg.mpr h1
      positivity
  have hQE_strict : StrictMonoOn (QE D n k) (Set.Icc D.lo D.hi) := by
    have hn2 : 2 ≤ n := by omega
    have hkm : k - 1 ≤ n - 2 := by omega
    let P : ℝ → ℝ := fun x => ∑ j ∈ Finset.range ((k - 1) + 1),
      ((n - 1).choose j : ℝ) * (1 - x) ^ j * x ^ (n - 1 - j)
    have hP_strict : StrictMonoOn P (Set.Icc 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
      · exact continuousOn_finsetSum _ fun j _ =>
          ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow j)).mul
            (continuousOn_id.pow _))
      · intro p hp
        rw [interior_Icc] at hp
        have hd := QE_poly_hasDerivAt_6 n (k - 1) hn2 hkm p
        rw [hd.deriv]
        have hch_pos : 0 < ((n - 2).choose (k - 1) : ℝ) := by
          exact_mod_cast Nat.choose_pos hkm
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < n - 1)
        have h1p : 0 < (1 - p) ^ (k - 1) := pow_pos (sub_pos.mpr hp.2) _
        have hp0 : 0 < p ^ (n - 2 - (k - 1)) := pow_pos hp.1 _
        positivity
    have hcdf_strict := cdf_strictMonoOn_6 D
    intro x hx y hy hxy
    have hkeq : (k - 1) + 1 = k := by omega
    have hQx : QE D n k x = P (D.cdf x) := by simp [QE, P, hkeq]
    have hQy : QE D n k y = P (D.cdf y) := by simp [QE, P, hkeq]
    rw [hQx, hQy]
    exact hP_strict (hcdf_b x hx) (hcdf_b y hy) (hcdf_strict hx hy hxy)
  exact ⟨hcont_QE, hQE_b, hQE_lo, hQE_hi, hQE_strict⟩

private lemma aesm_of_monotoneOn_6 (D : CHMSPricing.SpmMatroid.ValueDist) (f : ℝ → ℝ)
    (hf_mono : MonotoneOn f (Set.Icc D.lo D.hi)) :
    AEStronglyMeasurable f D.law := by
  let f_ext : ℝ → ℝ := fun θ => if θ < D.lo then f D.lo else if D.hi < θ then f D.hi else f θ
  have hf_ext_mono : Monotone f_ext := by
    intro x y hxy
    have hlo : D.lo ∈ Set.Icc D.lo D.hi := Set.left_mem_Icc.mpr D.lo_lt_hi.le
    have hhi : D.hi ∈ Set.Icc D.lo D.hi := Set.right_mem_Icc.mpr D.lo_lt_hi.le
    by_cases hx1 : x < D.lo <;> by_cases hy1 : y < D.lo
    · simp [f_ext, hx1, hy1]
    · by_cases hy2 : D.hi < y
      · simp [f_ext, hx1, hy1, hy2]
        exact hf_mono hlo hhi D.lo_lt_hi.le
      · have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨not_lt.mp hy1, not_lt.mp hy2⟩
        simp [f_ext, hx1, hy1, hy2]
        exact hf_mono hlo hy_icc hy_icc.1
    · exfalso; linarith
    · by_cases hx2 : D.hi < x <;> by_cases hy2 : D.hi < y
      · simp [f_ext, hx1, hy1, hx2, hy2]
      · exfalso; linarith
      · have hx_icc : x ∈ Set.Icc D.lo D.hi := ⟨not_lt.mp hx1, not_lt.mp hx2⟩
        simp [f_ext, hx1, hy1, hx2, hy2]
        exact hf_mono hx_icc hhi hx_icc.2
      · have hx_icc : x ∈ Set.Icc D.lo D.hi := ⟨not_lt.mp hx1, not_lt.mp hx2⟩
        have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨not_lt.mp hy1, not_lt.mp hy2⟩
        simp [f_ext, hx1, hy1, hx2, hy2]
        exact hf_mono hx_icc hy_icc hxy
  have hae : f =ᵐ[D.law] f_ext := by
    have hcompl := (law_props_6 D).2.1
    filter_upwards [ae_iff.mpr hcompl] with θ hθ_icc
    simp only [f_ext, if_neg (not_lt.mpr hθ_icc.1), if_neg (not_lt.mpr hθ_icc.2)]
  exact (hf_ext_mono.measurable.stronglyMeasurable.aestronglyMeasurable).congr hae.symm

private lemma integrable_of_bound_ae_6 (D : CHMSPricing.SpmMatroid.ValueDist) (f : ℝ → ℝ)
    (haesm : AEStronglyMeasurable f D.law) (M : ℝ) (_hM : 0 ≤ M)
    (hb : ∀ θ ∈ Set.Icc D.lo D.hi, |f θ| ≤ M) :
    Integrable f D.law := by
  rcases law_props_6 D with ⟨hlaw_univ, hcompl, _⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  refine Integrable.of_bound haesm M ?_
  filter_upwards [ae_iff.mpr hcompl] with θ hθ_icc
  simpa [Real.norm_eq_abs] using hb θ hθ_icc

private lemma aesm_of_continuousOn_6 (D : CHMSPricing.SpmMatroid.ValueDist) (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc D.lo D.hi)) :
    AEStronglyMeasurable f D.law := by
  have hcompl := (law_props_6 D).2.1
  have h1 : AEStronglyMeasurable f (D.law.restrict (Set.Icc D.lo D.hi)) :=
    hf_cont.aestronglyMeasurable measurableSet_Icc
  have hrestr : D.law.restrict (Set.Icc D.lo D.hi) = D.law := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr hcompl
  rwa [hrestr] at h1

noncomputable def formula2With_6 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ)
    (Q : ℝ → ℝ) (u θ : ℝ) : ℝ :=
  min (u + η * (θ - D.lo)) (sInf ((fun t => Q t + η * (θ - t)) '' Set.Icc D.lo θ))

private lemma formula2With_ICcond_6 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η)
    (Q : ℝ → ℝ) (hQ_nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ Q θ)
    (hQ_mono : MonotoneOn Q (Set.Icc D.lo D.hi))
    (u : ℝ) :
    ICcond D η Q (formula2With_6 D η Q u) := by
  set U := formula2With_6 D η Q u
  have hBdd : ∀ θ ∈ Set.Icc D.lo D.hi,
      BddBelow ((fun t => Q t + η * (θ - t)) '' Set.Icc D.lo θ) := by
    intro θ hθ
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h0 := hQ_nn t ⟨ht.1, ht.2.trans hθ.2⟩
    have h1 : 0 ≤ η * (θ - t) := mul_nonneg hη.le (sub_nonneg.mpr ht.2)
    linarith
  have hle_t : ∀ θ ∈ Set.Icc D.lo D.hi, ∀ t ∈ Set.Icc D.lo θ,
      U θ ≤ Q t + η * (θ - t) := by
    intro θ hθ t ht
    exact (min_le_right _ _).trans (csInf_le (hBdd θ hθ) ⟨t, ht, rfl⟩)
  have hlip : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, x ≤ y →
      0 ≤ U y - U x ∧ U y - U x ≤ η * (y - x) := by
    intro x hx y hy hxy
    constructor
    · simp only [sub_nonneg, U, formula2With_6]
      refine le_min ?_ ?_
      · have : u + η * (x - D.lo) ≤ u + η * (y - D.lo) := by nlinarith
        exact (min_le_left _ _).trans this
      · refine le_csInf ⟨_, ⟨y, ⟨hy.1, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases le_or_gt t x with htx | hxt
        · have h1 := csInf_le (hBdd x hx) ⟨t, ⟨ht.1, htx⟩, rfl⟩
          have h2 : Q t + η * (x - t) ≤ Q t + η * (y - t) := by nlinarith
          exact (min_le_right _ _).trans (h1.trans h2)
        · have hUx : U x ≤ Q x := by simpa [U] using hle_t x hx x ⟨hx.1, le_rfl⟩
          have hQx : Q x ≤ Q t + η * (y - t) := by
            have := hQ_mono hx ⟨ht.1, ht.2.trans hy.2⟩ hxt.le
            have : 0 ≤ η * (y - t) := mul_nonneg hη.le (sub_nonneg.mpr ht.2)
            linarith
          exact hUx.trans hQx
    · have hsub : U y - η * (y - x) ≤ U x := by
        simp only [U, formula2With_6]
        refine le_min ?_ ?_
        · have h1 : min (u + η * (y - D.lo))
              (sInf ((fun t => Q t + η * (y - t)) '' Set.Icc D.lo y)) ≤
              u + η * (y - D.lo) := min_le_left _ _
          linarith
        · refine le_csInf ⟨_, ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          have hyt := hle_t y hy t ⟨ht.1, ht.2.trans hxy⟩
          have hle_step : U y - η * (y - x) ≤ Q t + η * (x - t) := by linarith
          exact hle_step
      linarith
  have hle_Q : ∀ θ ∈ Set.Icc D.lo D.hi, U θ ≤ Q θ := fun θ hθ => by
    simpa using hle_t θ hθ θ ⟨hθ.1, le_rfl⟩
  have hderiv : ∀ θ ∈ Set.Ico D.lo D.hi, U θ < Q θ →
      HasDerivWithinAt U η (Set.Ici θ) θ := by
    intro θ hθ hlt
    set δ := min (D.hi - θ) ((Q θ - U θ) / (2 * η))
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hθ.2) (div_pos (sub_pos.mpr hlt) (by positivity))
    have hconst_aff : ∀ y ∈ Set.Icc θ (θ + δ), U y = U θ + η * (y - θ) := by
      intro y hy
      have hy_icc : y ∈ Set.Icc D.lo D.hi :=
        ⟨hθ.1.trans hy.1, hy.2.trans (by linarith [min_le_left (D.hi - θ) ((Q θ - U θ) / (2 * η))])⟩
      have hupper : U y ≤ U θ + η * (y - θ) := by
        linarith [(hlip θ ⟨hθ.1, hθ.2.le⟩ y hy_icc hy.1).2]
      have hlower : U θ + η * (y - θ) ≤ U y := by
        have hU_le_u : min (u + η * (θ - D.lo)) (sInf ((fun t => Q t + η * (θ - t)) '' Set.Icc D.lo θ)) ≤
            u + η * (θ - D.lo) := min_le_left _ _
        simp only [U, formula2With_6]
        refine le_min ?_ ?_
        · change U θ + η * (y - θ) ≤ u + η * (y - D.lo)
          dsimp only [U, formula2With_6]
          linarith
        · refine le_csInf ⟨_, ⟨y, ⟨hy_icc.1, le_rfl⟩, rfl⟩⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          rcases le_or_gt t θ with htθ | hθt
          · have hUt := hle_t θ ⟨hθ.1, hθ.2.le⟩ t ⟨ht.1, htθ⟩
            change U θ + η * (y - θ) ≤ Q t + η * (y - t)
            linarith
          · have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨ht.1, ht.2.trans hy_icc.2⟩
            have hQt : Q θ ≤ Q t := hQ_mono ⟨hθ.1, hθ.2.le⟩ ht_icc hθt.le
            have hηy : η * (y - θ) ≤ (Q θ - U θ) / 2 := by
              have hyδ : y - θ ≤ (Q θ - U θ) / (2 * η) := by
                linarith [hy.2, min_le_right (D.hi - θ) ((Q θ - U θ) / (2 * η))]
              calc η * (y - θ) ≤ η * ((Q θ - U θ) / (2 * η)) :=
                    mul_le_mul_of_nonneg_left hyδ hη.le
                _ = (Q θ - U θ) / 2 := by field_simp
            have h0 : 0 ≤ η * (y - t) := mul_nonneg hη.le (sub_nonneg.mpr ht.2)
            change U θ + η * (y - θ) ≤ Q t + η * (y - t)
            linarith
      exact le_antisymm hupper hlower
    have haff_deriv : HasDerivWithinAt (fun y => U θ + η * (y - θ)) η (Set.Ici θ) θ := by
      have hid := (hasDerivWithinAt_id θ (Set.Ici θ)).sub_const θ
      have hmul := hid.const_mul η
      have hadd := (hasDerivWithinAt_const θ (Set.Ici θ) (U θ)).fun_add hmul
      simpa using hadd
    have hev : U =ᶠ[nhdsWithin θ (Set.Ici θ)] (fun y => U θ + η * (y - θ)) := by
      rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨δ, hδ_pos, fun x hx => ?_⟩
      have hx_ball : |x - θ| < δ := by simpa [Real.dist_eq] using hx.1
      have hx_le : x ≤ θ + δ := by have := (abs_lt.mp hx_ball).2; linarith
      exact hconst_aff x ⟨hx.2, hx_le⟩
    exact haff_deriv.congr_of_eventuallyEq hev (by simp)
  exact ⟨hlip, hle_Q, hderiv⟩

private lemma continuousOn_of_ICcond_6 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η)
    (Q U : ℝ → ℝ) (hIC : ICcond D η Q U) :
    ContinuousOn U (Set.Icc D.lo D.hi) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / η, div_pos hε hη, fun y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  rcases le_total x y with hle | hle
  · obtain ⟨h0, h1⟩ := hIC.1 x hx y hy hle
    have hxy' : y - x < ε / η := (abs_lt.mp hxy).2
    rw [abs_of_nonneg h0]
    calc U y - U x ≤ η * (y - x) := h1
      _ < η * (ε / η) := mul_lt_mul_of_pos_left hxy' hη
      _ = ε := mul_div_cancel₀ ε hη.ne'
  · obtain ⟨h0, h1⟩ := hIC.1 y hy x hx hle
    have hxy' : x - y < ε / η := by linarith [(abs_lt.mp hxy).1]
    rw [abs_sub_comm, abs_of_nonneg h0]
    calc U x - U y ≤ η * (x - y) := h1
      _ < η * (ε / η) := mul_lt_mul_of_pos_left hxy' hη
      _ = ε := mul_div_cancel₀ ε hη.ne'

private lemma opt_U_lo_nonneg_6 (D : CHMSPricing.SpmMatroid.ValueDist) (η α : ℝ)
    (hη : 0 < η) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n k : ℕ)
    (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    0 ≤ U D.lo := by
  by_contra hlt
  push Not at hlt
  rcases hopt with ⟨⟨hQ_b, hQ_mono, hCIF, hIC⟩, hmax⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, hIC3⟩
  let U' := formula2With_6 D η Q 0
  have hQ_nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ Q θ := fun θ hθ => (hQ_b θ hθ).1
  have hIC' : ICcond D η Q U' := formula2With_ICcond_6 D η hη Q hQ_nn hQ_mono 0
  have hadm' : Admissible D η n k Q U' := ⟨hQ_b, hQ_mono, hCIF, hIC'⟩
  have hU_le_U' : ∀ θ ∈ Set.Icc D.lo D.hi, U θ ≤ U' θ := by
    intro θ hθ
    simp only [U', formula2With_6]
    refine le_min ?_ ?_
    · have := (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ hθ hθ.1).2
      linarith
    · refine le_csInf ⟨_, ⟨θ, ⟨hθ.1, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ.2⟩
      have := (hU_lip t ht_icc θ hθ ht.2).2
      have := hU_le_Q t ht_icc
      linarith
  have hU'_lo : U' D.lo = 0 := by
    simp only [U', formula2With_6, sub_self, mul_zero, add_zero]
    have hset : ((fun t => Q t + η * (D.lo - t)) '' Set.Icc D.lo D.lo) = {Q D.lo} := by
      ext y; simp [le_antisymm_iff]
    rw [hset, csInf_singleton]
    exact min_eq_left (hQ_nn D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le))
  have hU_cont : ContinuousOn U (Set.Icc D.lo D.hi) :=
    continuousOn_of_ICcond_6 D η hη Q U ⟨hU_lip, hU_le_Q, hIC3⟩
  have hU'_cont : ContinuousOn U' (Set.Icc D.lo D.hi) := continuousOn_of_ICcond_6 D η hη Q U' hIC'
  have hU_lt_near : ∃ b, D.lo < b ∧ b ≤ D.hi ∧ ∀ θ ∈ Set.Ioo D.lo b, U θ < U' θ := by
    have hdiff_cont : ContinuousOn (fun θ => U' θ - U θ) (Set.Icc D.lo D.hi) :=
      hU'_cont.sub hU_cont
    have h0pos : 0 < U' D.lo - U D.lo := by linarith
    have hc := (Metric.continuousOn_iff.mp hdiff_cont) D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le)
      ((U' D.lo - U D.lo) / 2) (by linarith)
    obtain ⟨δ, hδ_pos, hδ⟩ := hc
    refine ⟨min D.hi (D.lo + δ / 2), lt_min D.lo_lt_hi (by linarith), min_le_left _ _, fun θ hθ => ?_⟩
    have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨hθ.1.le, hθ.2.le.trans (min_le_left _ _)⟩
    have hdist : dist θ D.lo < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hθ.1)]
      linarith [hθ.2, min_le_right D.hi (D.lo + δ / 2)]
    have hd := hδ θ hθ_icc hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨b, hlob, hbhi, hlt_on⟩ := hU_lt_near
  rcases law_props_6 D with ⟨hlaw_univ, hcompl, _, hpos_oo⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  have hQ_aesm : AEStronglyMeasurable Q D.law := aesm_of_monotoneOn_6 D Q hQ_mono
  have hU_aesm : AEStronglyMeasurable U D.law := aesm_of_continuousOn_6 D U hU_cont
  have hU'_aesm : AEStronglyMeasurable U' D.law := aesm_of_continuousOn_6 D U' hU'_cont
  have hU_bd : ∀ θ ∈ Set.Icc D.lo D.hi, |U θ| ≤ max |U D.lo| 1 := fun θ hθ => by
    have h1 : U D.lo ≤ U θ := sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ hθ hθ.1).1
    have h2 : U θ ≤ 1 := (hU_le_Q θ hθ).trans (hQ_b θ hθ).2
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le (U D.lo), le_max_left |U D.lo| 1], h2.trans (le_max_right _ _)⟩
  have hU'_bd : ∀ θ ∈ Set.Icc D.lo D.hi, |U' θ| ≤ 1 := fun θ hθ => by
    have h1 : 0 ≤ U' θ := by
      have := (hIC'.1 D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ hθ hθ.1).1
      linarith
    have h2 : U' θ ≤ 1 := (hIC'.2.1 θ hθ).trans (hQ_b θ hθ).2
    rw [abs_of_nonneg h1]
    exact h2
  have hQ_int : Integrable Q D.law :=
    integrable_of_bound_ae_6 D Q hQ_aesm 1 zero_le_one fun θ hθ => by
      rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2
  have hU_int : Integrable U D.law :=
    integrable_of_bound_ae_6 D U hU_aesm _ (by positivity) hU_bd
  have hU'_int : Integrable U' D.law :=
    integrable_of_bound_ae_6 D U' hU'_aesm 1 zero_le_one hU'_bd
  have hθQ_int : Integrable (fun θ => α * θ * Q θ) D.law := by
    have ha : AEStronglyMeasurable (fun θ => α * θ * Q θ) D.law :=
      ((continuous_const.mul continuous_id).aestronglyMeasurable).mul hQ_aesm
    refine integrable_of_bound_ae_6 D _ ha (|α| * max |D.lo| |D.hi|) (by positivity) fun θ hθ => ?_
    rw [abs_mul, abs_mul]
    have hθ_bd : |θ| ≤ max |D.lo| |D.hi| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, hθ.1],
        hθ.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
    have hQ_abs : |Q θ| ≤ 1 := by rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2
    calc |α| * |θ| * |Q θ| ≤ |α| * max |D.lo| |D.hi| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθ_bd (abs_nonneg _)) hQ_abs (abs_nonneg _) (by positivity)
      _ = |α| * max |D.lo| |D.hi| := mul_one _
  have hobj_sub : obj D α Q U' - obj D α Q U = (1 - α) * ∫ θ, (U' θ - U θ) ∂D.law := by
    calc obj D α Q U' - obj D α Q U
        = ∫ θ, ((α * θ * Q θ + (1 - α) * U' θ) - (α * θ * Q θ + (1 - α) * U θ)) ∂D.law :=
          (integral_sub (hθQ_int.add (hU'_int.const_mul (1 - α)))
            (hθQ_int.add (hU_int.const_mul (1 - α)))).symm
      _ = ∫ θ, (1 - α) * (U' θ - U θ) ∂D.law := by
          refine integral_congr_ae (ae_of_all _ fun θ => by ring)
      _ = (1 - α) * ∫ θ, (U' θ - U θ) ∂D.law := integral_const_mul _ _
  have hpos_int : 0 < ∫ θ, (U' θ - U θ) ∂D.law := by
    have hnn : 0 ≤ᵐ[D.law] (fun θ => U' θ - U θ) := by
      filter_upwards [ae_iff.mpr hcompl] with θ hθ_icc
      exact sub_nonneg.mpr (hU_le_U' θ hθ_icc)
    have hdiff_int := hU'_int.sub hU_int
    have hinter_le : (∫ θ in Set.Ioo D.lo b, (U' θ - U θ) ∂D.law) ≤ ∫ θ, (U' θ - U θ) ∂D.law :=
      setIntegral_le_integral hdiff_int hnn
    have hpos_oo_int : 0 < ∫ θ in Set.Ioo D.lo b, (U' θ - U θ) ∂D.law := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Set.Ioo D.lo b ⊆ Function.support (fun θ => U' θ - U θ) ∩ Set.Ioo D.lo b :=
          fun θ hθ => ⟨ne_of_gt (sub_pos.mpr (hlt_on θ hθ)), hθ⟩
        exact (hpos_oo D.lo b le_rfl hlob hbhi).trans_le (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
        exact sub_nonneg.mpr (hU_le_U' θ ⟨hθ.1.le, hθ.2.le.trans hbhi⟩)
      · exact hdiff_int.integrableOn
    linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlt_obj : obj D α Q U < obj D α Q U' := by
    have : 0 < obj D α Q U' - obj D α Q U := by rw [hobj_sub]; positivity
    linarith
  linarith [hmax Q U' hadm']

private lemma cumAlloc_props_6 (D : CHMSPricing.SpmMatroid.ValueDist) (f : ℝ → ℝ)
    (hf_int : Integrable f D.law) (M : ℝ) (hM : 0 ≤ M)
    (hf_bd : ∀ θ ∈ Set.Icc D.lo D.hi, |f θ| ≤ M) :
    cumAlloc D f D.hi = 0 ∧
      (∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, x ≤ y →
        cumAlloc D f x - cumAlloc D f y = ∫ t in Set.Ioo x y, f t ∂D.law) ∧
      ContinuousOn (cumAlloc D f) (Set.Icc D.lo D.hi) := by
  rcases law_props_6 D with ⟨hlaw_univ, hcompl, hcount, _⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  have hhi : cumAlloc D f D.hi = 0 := by
    simp only [cumAlloc, Set.Icc_self]
    have h0 : D.law {D.hi} = 0 := hcount {D.hi} (Set.countable_singleton D.hi)
    rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure]
  have hsub : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, x ≤ y →
      cumAlloc D f x - cumAlloc D f y = ∫ t in Set.Ioo x y, f t ∂D.law := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · simp only [cumAlloc]
      have hunion : Set.Icc x D.hi = Set.Ico x y ∪ Set.Icc y D.hi := by
        ext t; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_or_ge t y with hlt2 | hge2
          · exact Or.inl ⟨h1, hlt2⟩
          · exact Or.inr ⟨hge2, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.le.trans hy.2⟩
          · exact ⟨hxy.trans h1, h2⟩
      have hdisj : Disjoint (Set.Ico x y) (Set.Icc y D.hi) := by
        rw [Set.disjoint_iff_forall_ne]
        rintro a ha _ hb rfl
        linarith [ha.2, hb.1]
      have hadd := setIntegral_union hdisj measurableSet_Icc hf_int.integrableOn hf_int.integrableOn
      rw [← hunion] at hadd
      have h_ae : Set.Ioo x y =ᵐ[D.law] Set.Ico x y := by
        rw [ae_eq_set]
        constructor
        · have : Set.Ioo x y \ Set.Ico x y = ∅ := by
            ext t
            simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_Ico, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨h1, h2⟩, h3⟩
            exact h3 ⟨h1.le, h2⟩
          rw [this, measure_empty]
        · have hsub_x : Set.Ico x y \ Set.Ioo x y ⊆ {x} := by
            intro t ⟨ht1, ht2⟩
            simp only [Set.mem_Ioo, not_and] at ht2
            have : t = x := le_antisymm (not_lt.mp (fun h => ht2 h ht1.2)) ht1.1
            simp [this]
          exact measure_mono_null hsub_x (hcount {x} (Set.countable_singleton x))
      rw [setIntegral_congr_set h_ae]
      linarith
  have hcont : ContinuousOn (cumAlloc D f) (Set.Icc D.lo D.hi) := by
    have hcdf_cont := cdf_continuousOn_6 D
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    rcases eq_or_lt_of_le (by linarith : 0 ≤ M + 1) with _ | hM1
    · exfalso; linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcdf_cont x hx (ε / (M + 1)) (div_pos hε hM1)
    refine ⟨δ, hδ_pos, fun y hy hxy => ?_⟩
    have hcdf_dist := hδ y hy hxy
    rw [Real.dist_eq] at hcdf_dist ⊢
    have h_law_le : ∀ a b : ℝ, D.lo ≤ a → a ≤ b → b ≤ D.hi →
        (D.law (Set.Ioo a b)).toReal ≤ D.cdf b - D.cdf a := by
      intro a b _ hab _
      have hsub_ic : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab
      have hdiff_eq : D.law (Set.Ioc a b) = D.law (Set.Iic b) - D.law (Set.Iic a) := by
        rw [show Set.Ioc a b = Set.Iic b \ Set.Iic a by ext t; simp [Set.mem_Ioc]]
        exact measure_sdiff hsub_ic measurableSet_Iic.nullMeasurableSet (measure_ne_top D.law _)
      have h_oo_le : D.law (Set.Ioo a b) ≤ D.law (Set.Ioc a b) :=
        measure_mono Set.Ioo_subset_Ioc_self
      have hreal : (D.law (Set.Ioo a b)).toReal ≤ (D.law (Set.Ioc a b)).toReal :=
        ENNReal.toReal_mono (measure_ne_top D.law _) h_oo_le
      have hdiff_real : (D.law (Set.Ioc a b)).toReal = D.cdf b - D.cdf a := by
        rw [hdiff_eq, ENNReal.toReal_sub_of_le (measure_mono hsub_ic) (measure_ne_top D.law _)]
        rfl
      linarith
    rcases le_total x y with hle | hle
    · rw [abs_sub_comm, hsub x hx y hy hle]
      have hint_abs : |∫ t in Set.Ioo x y, f t ∂D.law| ≤ M * (D.law (Set.Ioo x y)).toReal := by
        calc |∫ t in Set.Ioo x y, f t ∂D.law|
            = ‖∫ t in Set.Ioo x y, f t ∂D.law‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ t in Set.Ioo x y, ‖f t‖ ∂D.law := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Set.Ioo x y, M ∂D.law := by
              refine setIntegral_mono_on (hf_int.norm.integrableOn) (integrable_const M |>.integrableOn)
                measurableSet_Ioo fun t ht => ?_
              simpa [Real.norm_eq_abs] using hf_bd t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩
          _ = M * (D.law (Set.Ioo x y)).toReal := by
              simp [Measure.real, mul_comm]
      have h1 := h_law_le x y hx.1 hle hy.2
      have h2 : M * (D.law (Set.Ioo x y)).toReal ≤ M * (D.cdf y - D.cdf x) :=
        mul_le_mul_of_nonneg_left h1 hM
      have h3 : D.cdf y - D.cdf x < ε / (M + 1) := (abs_lt.mp hcdf_dist).2
      have h4 : M * (D.cdf y - D.cdf x) ≤ M * (ε / (M + 1)) :=
        mul_le_mul_of_nonneg_left h3.le hM
      have h5 : M * (ε / (M + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hM1]
        nlinarith
      linarith
    · rw [hsub y hy x hx hle]
      have hint_abs : |∫ t in Set.Ioo y x, f t ∂D.law| ≤ M * (D.law (Set.Ioo y x)).toReal := by
        calc |∫ t in Set.Ioo y x, f t ∂D.law|
            = ‖∫ t in Set.Ioo y x, f t ∂D.law‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ t in Set.Ioo y x, ‖f t‖ ∂D.law := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Set.Ioo y x, M ∂D.law := by
              refine setIntegral_mono_on (hf_int.norm.integrableOn) (integrable_const M |>.integrableOn)
                measurableSet_Ioo fun t ht => ?_
              simpa [Real.norm_eq_abs] using hf_bd t ⟨hy.1.trans ht.1.le, ht.2.le.trans hx.2⟩
          _ = M * (D.law (Set.Ioo y x)).toReal := by
              simp [Measure.real, mul_comm]
      have h1 := h_law_le y x hy.1 hle hx.2
      have h2 : M * (D.law (Set.Ioo y x)).toReal ≤ M * (D.cdf x - D.cdf y) :=
        mul_le_mul_of_nonneg_left h1 hM
      have h3 : D.cdf x - D.cdf y < ε / (M + 1) := by linarith [(abs_lt.mp hcdf_dist).1]
      have h4 : M * (D.cdf x - D.cdf y) ≤ M * (ε / (M + 1)) :=
        mul_le_mul_of_nonneg_left h3.le hM
      have h5 : M * (ε / (M + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ hM1]
        nlinarith
      linarith
  exact ⟨hhi, hsub, hcont⟩

private lemma partA_caseB_6
    (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ)
    (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U)
    (hU_cont : ContinuousOn U (Set.Icc D.lo D.hi)) (hU_lo_nn : 0 ≤ U D.lo)
    (hQ_aesm : AEStronglyMeasurable Q D.law) (hQ_int : Integrable Q D.law) (hQE_int : Integrable (QE D n k) D.law)
    (hcumQ_sub : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, x ≤ y →
      cumAlloc D Q x - cumAlloc D Q y = ∫ t in Set.Ioo x y, Q t ∂D.law)
    (hcumQ_cont : ContinuousOn (cumAlloc D Q) (Set.Icc D.lo D.hi))
    (hcumQE_sub : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, x ≤ y →
      cumAlloc D (QE D n k) x - cumAlloc D (QE D n k) y = ∫ t in Set.Ioo x y, QE D n k t ∂D.law)
    (hcumQE_cont : ContinuousOn (cumAlloc D (QE D n k)) (Set.Icc D.lo D.hi))
    (θ0 : ℝ) (hθ0 : θ0 ∈ Set.Icc D.lo D.hi)
    (hslack : cumAlloc D Q θ0 - cumAlloc D (QE D n k) θ0 < 0)
    (ε0 : ℝ) (hε0_pos : 0 < ε0) (hε0_eq : ε0 = (Q θ0 - U θ0) / 2)
    (b1 θ1_0 : ℝ) (hθ0_10 : θ0 < θ1_0) (h10_b1 : θ1_0 ≤ b1)
    (hU_le_ε0 : ∀ t ∈ Set.Icc θ0 b1, U t ≤ Q θ0 - ε0)
    (h10_hi : θ1_0 ≤ D.hi) (h10_icc : θ1_0 ∈ Set.Icc D.lo D.hi)
    (B : ℝ → ℝ) (s0 : ℝ) (hs0_pos : 0 < s0) (hs0_le1 : s0 ≤ 1)
    (hB_bd : ∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ B t ∧ B t ≤ 1)
    (hB_zero : ∀ t ≤ θ1_0, B t = 0)
    (hB_props : ∀ s ∈ Set.Icc 0 s0,
      (∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ Q t + s * B t ∧ Q t + s * B t ≤ 1) ∧
      MonotoneOn (fun t => Q t + s * B t) (Set.Icc D.lo D.hi) ∧
      ∀ t ∈ Set.Icc θ0 D.hi, cumAlloc D (fun w => Q w + s * B w) t ≤ cumAlloc D (QE D n k) t)
    (hB_aesm : AEStronglyMeasurable B D.law)
    (hB_pos : 0 < ∫ t in Set.Ioo θ1_0 D.hi, B t ∂D.law)
    (hC0_raw_eq : ∫ t in Set.Ioo θ1_0 D.hi, B t ∂D.law = ∫ t in Set.Icc θ1_0 D.hi, B t ∂D.law)
    (hB_int : Integrable B D.law)
    (hleft_empty : ({ t ∈ Set.Icc D.lo θ0 | cumAlloc D Q t = cumAlloc D (QE D n k) t } : Set ℝ).Nonempty) :
    False := by
  rcases hopt.1 with ⟨hQ_b, hQ_mono, hCIF, hIC⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, hIC3⟩
  rcases QE_props_6 D n k hk hkn with ⟨hQE_cont, hQE_b, hQE_lo, hQE_hi, hQE_strict⟩
  rcases law_props_6 D with ⟨hlaw_univ, hcompl, hcount, hpos_oo⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  set C0_raw := ∫ t in Set.Ioo θ1_0 D.hi, B t ∂D.law
  have hC0_raw_pos : 0 < C0_raw := hB_pos
  let S_tie_left : Set ℝ := { t ∈ Set.Icc D.lo θ0 | cumAlloc D Q t = cumAlloc D (QE D n k) t }
  have hSL_bdd : BddAbove S_tie_left := ⟨θ0, fun t ht => ht.1.2⟩
  have hSL_closed : IsClosed S_tie_left := by
    have hsub : Set.Icc D.lo θ0 ⊆ Set.Icc D.lo D.hi := Set.Icc_subset_Icc le_rfl hθ0.2
    have hc := (hcumQ_cont.sub hcumQE_cont).mono hsub
    have hpre : S_tie_left = Set.Icc D.lo θ0 ∩ (fun t => cumAlloc D Q t - cumAlloc D (QE D n k) t) ⁻¹' {0} := by
      ext t; simp [S_tie_left, sub_eq_zero]
    rw [hpre]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t_left := sSup S_tie_left
  have ht_left_mem : t_left ∈ S_tie_left := hSL_closed.csSup_mem hleft_empty hSL_bdd
  have ht_left_icc : t_left ∈ Set.Icc D.lo D.hi := ⟨ht_left_mem.1.1, ht_left_mem.1.2.trans hθ0.2⟩
  have ht_left_lt : t_left < θ0 := lt_of_le_of_ne ht_left_mem.1.2 (fun heq => by
    have := ht_left_mem.2
    rw [heq] at this
    linarith)
  have hcum_gt_above : ∀ t ∈ Set.Ioc t_left θ0, cumAlloc D Q t < cumAlloc D (QE D n k) t := by
    intro t ht
    refine lt_of_le_of_ne (hCIF t ⟨ht_left_icc.1.trans ht.1.le, ht.2.trans hθ0.2⟩) (fun heq => ?_)
    have htS : t ∈ S_tie_left := ⟨⟨ht_left_icc.1.trans ht.1.le, ht.2⟩, heq⟩
    linarith [le_csSup hSL_bdd htS, ht.1]
  have hmin_left : ∀ a : ℝ, t_left < a → a ≤ θ0 →
      ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc a θ0, m ≤ cumAlloc D (QE D n k) t - cumAlloc D Q t := by
    intro a ha ha0
    have hsub : Set.Icc a θ0 ⊆ Set.Icc D.lo D.hi := Set.Icc_subset_Icc (ht_left_icc.1.trans ha.le) hθ0.2
    have hc := (hcumQE_cont.sub hcumQ_cont).mono hsub
    obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, ha0⟩ hc
    refine ⟨cumAlloc D (QE D n k) t_min - cumAlloc D Q t_min, ?_, fun t ht => ht_min ht⟩
    linarith [hcum_gt_above t_min ⟨ha.trans_le ht_min_mem.1, ht_min_mem.2⟩]
  -- Choose θ1 ∈ (θ0, (θ0 + θ1_0) / 2] with cdf θ1 - cdf θ0 ≤ s0 * C0_raw / 4
  let mid_θ := (θ0 + θ1_0) / 2
  have hθ0_mid : θ0 < mid_θ := by dsimp [mid_θ]; linarith
  have hmid_10 : mid_θ < θ1_0 := by dsimp [mid_θ]; linarith
  have hex_θ1 : ∃ θ1, θ0 < θ1 ∧ θ1 ≤ mid_θ ∧ D.cdf θ1 - D.cdf θ0 ≤ s0 * C0_raw / 4 := by
    have hpos_q : 0 < s0 * C0_raw / 4 := by positivity
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (cdf_continuousOn_6 D) θ0 hθ0 (s0 * C0_raw / 4) hpos_q
    refine ⟨min mid_θ (θ0 + δ / 2), lt_min hθ0_mid (by linarith), min_le_left _ _, ?_⟩
    have hθ1_icc : min mid_θ (θ0 + δ / 2) ∈ Set.Icc D.lo D.hi :=
      ⟨hθ0.1.trans (lt_min hθ0_mid (by linarith)).le, (min_le_left _ _).trans (hmid_10.le.trans h10_hi)⟩
    have hdist : dist (min mid_θ (θ0 + δ / 2)) θ0 < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_min hθ0_mid (by linarith)))]
      linarith [min_le_right mid_θ (θ0 + δ / 2)]
    have hd := hδ _ hθ1_icc hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨θ1, hθ01, hθ1_mid, hcdf_diff⟩ := hex_θ1
  have hθ1_lt_10 : θ1 < θ1_0 := hθ1_mid.trans_lt hmid_10
  have hθ1_icc : θ1 ∈ Set.Icc D.lo D.hi := ⟨hθ0.1.trans hθ01.le, hθ1_lt_10.le.trans h10_hi⟩
  -- Build ε > 0 and CIF bound on [D.lo, θ0]
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε0 ∧ ε ≤ s0 * C0_raw / 4 ∧
      (∀ t ∈ Set.Icc D.lo θ0,
        ∫ w in Set.Ico D.lo t, (Q w - (if w ≤ θ1 then min (Q w) (Q θ0 - ε) else Q w)) ∂D.law ≤
          cumAlloc D (QE D n k) t - cumAlloc D Q t) := by
    by_cases hQ_drop : ∃ a ∈ Set.Ioo t_left θ0, Q a < Q θ0
    · obtain ⟨a, ha_oo, hQa_lt⟩ := hQ_drop
      have ha_icc : a ∈ Set.Icc D.lo D.hi := ⟨ht_left_icc.1.trans ha_oo.1.le, ha_oo.2.le.trans hθ0.2⟩
      obtain ⟨ma, hma_pos, hma_le⟩ := hmin_left a ha_oo.1 ha_oo.2.le
      let ε := min ε0 (min ((Q θ0 - Q a) / 2) (min ma (s0 * C0_raw / 4)))
      have hε_pos : 0 < ε := lt_min hε0_pos (lt_min (by linarith) (lt_min hma_pos (by positivity)))
      refine ⟨ε, hε_pos, min_le_left _ _, (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
      have hε_drop : ε ≤ (Q θ0 - Q a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_ma : ε ≤ ma := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      let Q_low : ℝ → ℝ := fun w => if w ≤ θ1 then min (Q w) (Q θ0 - ε) else Q w
      have hQ_low_mono : MonotoneOn Q_low (Set.Icc D.lo D.hi) := by
        intro x hx y hy hxy
        by_cases hx1 : x ≤ θ1 <;> by_cases hy1 : y ≤ θ1
        · simp only [Q_low, if_pos hx1, if_pos hy1]; exact min_le_min (hQ_mono hx hy hxy) le_rfl
        · simp only [Q_low, if_pos hx1, if_neg hy1]; exact (min_le_left _ _).trans (hQ_mono hx hy hxy)
        · exfalso; exact hx1 (hxy.trans hy1)
        · simp only [Q_low, if_neg hx1, if_neg hy1]; exact hQ_mono hx hy hxy
      have hQ_low_b : ∀ w ∈ Set.Icc D.lo D.hi, 0 ≤ Q_low w ∧ Q_low w ≤ 1 := by
        intro w hw
        by_cases hw1 : w ≤ θ1
        · simp only [Q_low, if_pos hw1]
          have h0 : 0 ≤ Q θ0 - ε := by
            have hU0 : 0 ≤ U θ0 := le_trans hU_lo_nn (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ0 hθ0 hθ0.1).1)
            have hε_ε0 : ε ≤ ε0 := min_le_left _ _
            linarith only [hU0, hU_le_Q θ0 hθ0, hε_ε0, hε0_eq]
          exact ⟨le_min (hQ_b w hw).1 h0, (min_le_left _ _).trans (hQ_b w hw).2⟩
        · simp only [Q_low, if_neg hw1]; exact hQ_b w hw
      have hQ_low_int : Integrable Q_low D.law :=
        integrable_of_bound_ae_6 D Q_low (aesm_of_monotoneOn_6 D Q_low hQ_low_mono) 1 zero_le_one
          fun w hw => by rw [abs_of_nonneg (hQ_low_b w hw).1]; exact (hQ_low_b w hw).2
      intro t ht
      have hdiff_nn : ∀ w ∈ Set.Icc D.lo D.hi, 0 ≤ Q w - Q_low w := fun w _ => by
        by_cases hw1 : w ≤ θ1 <;> simp [Q_low, hw1]
      have hzero_below : ∀ w ∈ Set.Icc D.lo a, Q w - Q_low w = 0 := fun w hw => by
        have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw.1, hw.2.trans ha_icc.2⟩
        have hQw : Q w ≤ Q a := hQ_mono hw_icc ha_icc hw.2
        have hw1 : w ≤ θ1 := hw.2.trans (ha_oo.2.le.trans hθ01.le)
        simp only [Q_low, if_pos hw1]
        rw [min_eq_left (by linarith), sub_self]
      rcases le_or_gt t a with hta | hat
      · have hint0 : ∫ w in Set.Ico D.lo t, (Q w - Q_low w) ∂D.law = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => hzero_below w ⟨hw.1, hw.2.le.trans hta⟩
        rw [hint0]
        linarith [hCIF t ⟨ht.1, ht.2.trans hθ0.2⟩]
      · calc ∫ w in Set.Ico D.lo t, (Q w - Q_low w) ∂D.law
            ≤ ∫ _ in Set.Ico D.lo t, ε ∂D.law := by
              refine setIntegral_mono_on (hQ_int.sub hQ_low_int).integrableOn
                (integrable_const ε |>.integrableOn) measurableSet_Ico fun w hw => ?_
              have hw1 : w ≤ θ1 := hw.2.le.trans (ht.2.trans hθ01.le)
              have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw.1, hw.2.le.trans (ht.2.trans hθ0.2)⟩
              have hQw : Q w ≤ Q θ0 := hQ_mono hw_icc hθ0 (hw.2.le.trans ht.2)
              simp only [Q_low, if_pos hw1]
              rcases le_total (Q w) (Q θ0 - ε) with hle | hle
              · rw [min_eq_left hle]; linarith [hε_pos]
              · rw [min_eq_right hle]; linarith
          _ ≤ ε := by
              simp [Measure.real]
              exact mul_le_of_le_one_left hε_pos.le
                ((ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                  (by simp [hlaw_univ]))
          _ ≤ ma := hε_ma
          _ ≤ cumAlloc D (QE D n k) t - cumAlloc D Q t := hma_le t ⟨hat.le, ht.2⟩
    · -- Subcase B2: ∀ a ∈ Set.Ioo t_left θ0, Q a = Q θ0
      push Not at hQ_drop
      have hQ_eq_below : ∀ a ∈ Set.Ioo t_left θ0, Q a = Q θ0 := fun a ha =>
        le_antisymm (hQ_mono ⟨ht_left_icc.1.trans ha.1.le, ha.2.le.trans hθ0.2⟩ hθ0 ha.2.le) (hQ_drop a ha)
      have hQE_lt_Q0 : QE D n k t_left < Q θ0 := by
        by_contra hle; push Not at hle
        have hpos_int : 0 < ∫ w in Set.Ioo t_left θ0, (Q θ0 - QE D n k w) ∂D.law := by
          have heq : ∫ w in Set.Ioo t_left θ0, (Q θ0 - QE D n k w) ∂D.law =
              ∫ w in Set.Ioo t_left θ0, (Q w - QE D n k w) ∂D.law :=
            setIntegral_congr_fun measurableSet_Ioo fun w hw => by rw [hQ_eq_below w hw]
          rw [heq, integral_sub hQ_int.integrableOn hQE_int.integrableOn,
            ← hcumQ_sub t_left ht_left_icc θ0 hθ0 ht_left_lt.le,
            ← hcumQE_sub t_left ht_left_icc θ0 hθ0 ht_left_lt.le]
          linarith [ht_left_mem.2]
        have hle0 : ∫ w in Set.Ioo t_left θ0, (Q θ0 - QE D n k w) ∂D.law ≤ 0 := by
          refine setIntegral_nonpos measurableSet_Ioo fun w hw => ?_
          have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨ht_left_icc.1.trans hw.1.le, hw.2.le.trans hθ0.2⟩
          have := hQE_strict ht_left_icc hw_icc hw.1
          linarith
        linarith
      have hQ_below_left : ∀ w ∈ Set.Ico D.lo t_left, Q w ≤ QE D n k t_left := by
        intro w hw
        by_contra hgt; push Not at hgt
        have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw.1, hw.2.le.trans ht_left_icc.2⟩
        have hpos_int : 0 < ∫ y in Set.Ioo w t_left, (Q y - QE D n k y) ∂D.law := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae]
          · have hsub : Set.Ioo w t_left ⊆ Function.support (fun y => Q y - QE D n k y) ∩ Set.Ioo w t_left := by
              intro y hy
              have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨hw.1.trans hy.1.le, hy.2.le.trans ht_left_icc.2⟩
              have hQy := hQ_mono hw_icc hy_icc hy.1.le
              have hQEy := hQE_strict hy_icc ht_left_icc hy.2
              exact ⟨ne_of_gt (by linarith), hy⟩
            exact (hpos_oo w t_left hw.1 hw.2 ht_left_icc.2).trans_le (measure_mono hsub)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
            have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨hw.1.trans hy.1.le, hy.2.le.trans ht_left_icc.2⟩
            have hQy := hQ_mono hw_icc hy_icc hy.1.le
            have hQEy := hQE_strict hy_icc ht_left_icc hy.2
            change (0 : ℝ) ≤ Q y - QE D n k y
            linarith only [hgt, hQy, hQEy]
          · exact (hQ_int.sub hQE_int).integrableOn
        have hsub_eq : ∫ y in Set.Ioo w t_left, (Q y - QE D n k y) ∂D.law =
            (cumAlloc D Q w - cumAlloc D (QE D n k) w) := by
          rw [integral_sub hQ_int.integrableOn hQE_int.integrableOn,
            ← hcumQ_sub w hw_icc t_left ht_left_icc hw.2.le,
            ← hcumQE_sub w hw_icc t_left ht_left_icc hw.2.le]
          linarith [ht_left_mem.2]
        linarith [hCIF w hw_icc]
      -- Pick d ∈ (t_left, θ0] with QE d < Q θ0
      have hex_d : ∃ d, t_left < d ∧ d ≤ θ0 ∧ QE D n k d < Q θ0 := by
        have hgap := sub_pos.mpr hQE_lt_Q0
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hQE_cont t_left ht_left_icc
          ((Q θ0 - QE D n k t_left) / 2) (by linarith)
        refine ⟨min θ0 (t_left + δ / 2), lt_min ht_left_lt (by linarith), min_le_left _ _, ?_⟩
        have hd_icc : min θ0 (t_left + δ / 2) ∈ Set.Icc D.lo D.hi :=
          ⟨ht_left_icc.1.trans (lt_min ht_left_lt (by linarith)).le, (min_le_left _ _).trans hθ0.2⟩
        have hdist : dist (min θ0 (t_left + δ / 2)) t_left < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_min ht_left_lt (by linarith)))]
          linarith [min_le_right θ0 (t_left + δ / 2)]
        have hd := hδ _ hd_icc hdist
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      obtain ⟨d, htd_lt, hd_le, hQEd_lt⟩ := hex_d
      obtain ⟨md, hmd_pos, hmd_le⟩ := hmin_left d htd_lt hd_le
      let ε := min ε0 (min ((Q θ0 - QE D n k t_left) / 2) (min (Q θ0 - QE D n k d) (min md (s0 * C0_raw / 4))))
      have hε_pos : 0 < ε := lt_min hε0_pos (lt_min (by linarith) (lt_min (by linarith) (lt_min hmd_pos (by positivity))))
      refine ⟨ε, hε_pos, min_le_left _ _,
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))), ?_⟩
      have hε_left : ε ≤ (Q θ0 - QE D n k t_left) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hε_d : ε ≤ Q θ0 - QE D n k d := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hε_md : ε ≤ md := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      let Q_low : ℝ → ℝ := fun w => if w ≤ θ1 then min (Q w) (Q θ0 - ε) else Q w
      have hQ_low_mono : MonotoneOn Q_low (Set.Icc D.lo D.hi) := by
        intro x hx y hy hxy
        by_cases hx1 : x ≤ θ1 <;> by_cases hy1 : y ≤ θ1
        · simp only [Q_low, if_pos hx1, if_pos hy1]; exact min_le_min (hQ_mono hx hy hxy) le_rfl
        · simp only [Q_low, if_pos hx1, if_neg hy1]; exact (min_le_left _ _).trans (hQ_mono hx hy hxy)
        · exfalso; exact hx1 (hxy.trans hy1)
        · simp only [Q_low, if_neg hx1, if_neg hy1]; exact hQ_mono hx hy hxy
      have hQ_low_b : ∀ w ∈ Set.Icc D.lo D.hi, 0 ≤ Q_low w ∧ Q_low w ≤ 1 := by
        intro w hw
        by_cases hw1 : w ≤ θ1
        · simp only [Q_low, if_pos hw1]
          have h0 : 0 ≤ Q θ0 - ε := by
            have hU0 : 0 ≤ U θ0 := le_trans hU_lo_nn (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ0 hθ0 hθ0.1).1)
            have hε_ε0 : ε ≤ ε0 := min_le_left _ _
            linarith only [hU0, hU_le_Q θ0 hθ0, hε_ε0, hε0_eq]
          exact ⟨le_min (hQ_b w hw).1 h0, (min_le_left _ _).trans (hQ_b w hw).2⟩
        · simp only [Q_low, if_neg hw1]; exact hQ_b w hw
      have hQ_low_int : Integrable Q_low D.law :=
        integrable_of_bound_ae_6 D Q_low (aesm_of_monotoneOn_6 D Q_low hQ_low_mono) 1 zero_le_one
          fun w hw => by rw [abs_of_nonneg (hQ_low_b w hw).1]; exact (hQ_low_b w hw).2
      have hzero_below : ∀ w ∈ Set.Ico D.lo t_left, Q w - Q_low w = 0 := fun w hw => by
        have hw1 : w ≤ θ1 := hw.2.le.trans (ht_left_lt.le.trans hθ01.le)
        have hQw := hQ_below_left w hw
        simp only [Q_low, if_pos hw1]
        rw [min_eq_left (by linarith), sub_self]
      intro t ht
      rcases le_or_gt t t_left with htt | htl
      · have hae_sub : (Set.Ico D.lo t : Set ℝ) =ᵐ[D.law] (Set.Ico D.lo t ∩ Set.Ico D.lo t_left : Set ℝ) := by
          rw [ae_eq_set]
          constructor
          · have hsub : Set.Ico D.lo t \ (Set.Ico D.lo t ∩ Set.Ico D.lo t_left) ⊆ {t_left} := by
              intro w ⟨hw1, hw2⟩
              simp only [Set.mem_singleton_iff]
              by_contra hne
              exact hw2 ⟨hw1, ⟨hw1.1, lt_of_le_of_ne (hw1.2.le.trans htt) hne⟩⟩
            exact measure_mono_null hsub (hcount {t_left} (Set.countable_singleton t_left))
          · rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty]
        have hint0 : ∫ w in Set.Ico D.lo t, (Q w - Q_low w) ∂D.law = 0 := by
          rw [setIntegral_congr_set hae_sub]
          refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => hzero_below w hw.2
        rw [hint0]
        linarith [hCIF t ⟨ht.1, ht.2.trans hθ0.2⟩]
      · rcases le_or_gt t d with htd | hdt
        · have hae_t : (Set.Ico D.lo t : Set ℝ) =ᵐ[D.law] (Set.Ico D.lo t_left ∪ Set.Ioo t_left t : Set ℝ) := by
            rw [ae_eq_set]
            constructor
            · have hsub : Set.Ico D.lo t \ (Set.Ico D.lo t_left ∪ Set.Ioo t_left t) ⊆ {t_left} := by
                intro w ⟨hw1, hw2⟩
                simp only [Set.mem_singleton_iff]
                rcases lt_trichotomy w t_left with h1 | h1 | h1
                · exact False.elim (hw2 (Or.inl ⟨hw1.1, h1⟩))
                · exact h1
                · exact False.elim (hw2 (Or.inr ⟨h1, hw1.2⟩))
              exact measure_mono_null hsub (hcount {t_left} (Set.countable_singleton t_left))
            · have : (Set.Ico D.lo t_left ∪ Set.Ioo t_left t) \ Set.Ico D.lo t = ∅ := by
                ext w; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ico, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]
                rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
                · exact h3 ⟨h1, h2.trans htl⟩
                · exact h3 ⟨ht_left_icc.1.trans h1.le, h2⟩
              rw [this, measure_empty]
          have hdisj : Disjoint (Set.Ico D.lo t_left) (Set.Ioo t_left t) := by
            rw [Set.disjoint_iff_forall_ne]; rintro x hx _ hy rfl; linarith [hx.2, hy.1]
          have hdiff_int : Integrable (fun w => Q w - Q_low w) D.law := hQ_int.sub hQ_low_int
          have hint_split : ∫ w in Set.Ico D.lo t, (Q w - Q_low w) ∂D.law =
              ∫ w in Set.Ioo t_left t, (Q w - Q_low w) ∂D.law := by
            rw [setIntegral_congr_set hae_t, setIntegral_union hdisj measurableSet_Ioo
              hdiff_int.integrableOn hdiff_int.integrableOn]
            have h0 : ∫ w in Set.Ico D.lo t_left, (Q w - Q_low w) ∂D.law = 0 :=
              setIntegral_eq_zero_of_forall_eq_zero hzero_below
            rw [h0, zero_add]
          have h_ub : ∫ w in Set.Ioo t_left t, (Q w - Q_low w) ∂D.law ≤
              ∫ w in Set.Ioo t_left t, (Q θ0 - QE D n k w) ∂D.law := by
            refine setIntegral_mono_on (hQ_int.sub hQ_low_int).integrableOn
              ((integrable_const (Q θ0)).sub hQE_int |>.integrableOn) measurableSet_Ioo fun w hw => ?_
            have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨ht_left_icc.1.trans hw.1.le, hw.2.le.trans (ht.2.trans hθ0.2)⟩
            have hQ_eq : Q w = Q θ0 := hQ_eq_below w ⟨hw.1, hw.2.trans_le ht.2⟩
            have hw1 : w ≤ θ1 := hw.2.le.trans (ht.2.trans hθ01.le)
            have hdiff_le : Q w - Q_low w ≤ ε := by
              simp only [Q_low, if_pos hw1]
              rcases le_total (Q w) (Q θ0 - ε) with hle | hle
              · rw [min_eq_left hle]; linarith [hε_pos]
              · rw [min_eq_right hle, hQ_eq]; ring_nf; linarith
            have hQE_wd : QE D n k w ≤ QE D n k d :=
              (hQE_strict.monotoneOn) hw_icc ⟨ht_left_icc.1.trans htd_lt.le, hd_le.trans hθ0.2⟩ (hw.2.le.trans htd)
            linarith
          have h_rhs : ∫ w in Set.Ioo t_left t, (Q θ0 - QE D n k w) ∂D.law =
              cumAlloc D (QE D n k) t - cumAlloc D Q t := by
            have heq : ∫ w in Set.Ioo t_left t, (Q θ0 - QE D n k w) ∂D.law =
                ∫ w in Set.Ioo t_left t, (Q w - QE D n k w) ∂D.law :=
              setIntegral_congr_fun measurableSet_Ioo fun w hw => by rw [hQ_eq_below w ⟨hw.1, hw.2.trans_le ht.2⟩]
            have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨ht.1, ht.2.trans hθ0.2⟩
            rw [heq, integral_sub hQ_int.integrableOn hQE_int.integrableOn,
              ← hcumQ_sub t_left ht_left_icc t ht_icc htl.le,
              ← hcumQE_sub t_left ht_left_icc t ht_icc htl.le]
            linarith [ht_left_mem.2]
          linarith
        · calc ∫ w in Set.Ico D.lo t, (Q w - Q_low w) ∂D.law
              ≤ ∫ _ in Set.Ico D.lo t, ε ∂D.law := by
                refine setIntegral_mono_on (hQ_int.sub hQ_low_int).integrableOn
                  (integrable_const ε |>.integrableOn) measurableSet_Ico fun w hw => ?_
                have hw1 : w ≤ θ1 := hw.2.le.trans (ht.2.trans hθ01.le)
                have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw.1, hw.2.le.trans (ht.2.trans hθ0.2)⟩
                have hQw : Q w ≤ Q θ0 := hQ_mono hw_icc hθ0 (hw.2.le.trans ht.2)
                simp only [Q_low, if_pos hw1]
                rcases le_total (Q w) (Q θ0 - ε) with hle | hle
                · rw [min_eq_left hle]; linarith [hε_pos]
                · rw [min_eq_right hle]; linarith
            _ ≤ ε := by
                simp [Measure.real]
                exact mul_le_of_le_one_left hε_pos.le
                  ((ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                    (by simp [hlaw_univ]))
            _ ≤ md := hε_md
            _ ≤ cumAlloc D (QE D n k) t - cumAlloc D Q t := hmd_le t ⟨hdt.le, ht.2⟩
  -- Unified perturbation from hex_eps
  obtain ⟨ε, hε_pos, hε_ε0, hε_C0, h_cif_left⟩ := hex_eps
  let Q_low : ℝ → ℝ := fun w => if w ≤ θ1 then min (Q w) (Q θ0 - ε) else Q w
  have hQ_low_eq_above : ∀ w, θ1 < w → Q_low w = Q w := fun w hw => by simp [Q_low, not_le.mpr hw]
  have hQ_low_b : ∀ w ∈ Set.Icc D.lo D.hi, 0 ≤ Q_low w ∧ Q_low w ≤ 1 := fun w hw => by
    by_cases hw1 : w ≤ θ1
    · simp only [Q_low, if_pos hw1]
      have h0 : 0 ≤ Q θ0 - ε := by
        have hU0 : 0 ≤ U θ0 := le_trans hU_lo_nn (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ0 hθ0 hθ0.1).1)
        linarith only [hU0, hU_le_Q θ0 hθ0, hε_ε0, hε0_eq]
      exact ⟨le_min (hQ_b w hw).1 h0, (min_le_left _ _).trans (hQ_b w hw).2⟩
    · simp only [Q_low, if_neg hw1]; exact hQ_b w hw
  have hQ_low_mono : MonotoneOn Q_low (Set.Icc D.lo D.hi) := by
    intro x hx y hy hxy
    by_cases hx1 : x ≤ θ1 <;> by_cases hy1 : y ≤ θ1
    · simp only [Q_low, if_pos hx1, if_pos hy1]; exact min_le_min (hQ_mono hx hy hxy) le_rfl
    · simp only [Q_low, if_pos hx1, if_neg hy1]; exact (min_le_left _ _).trans (hQ_mono hx hy hxy)
    · exfalso; exact hx1 (hxy.trans hy1)
    · simp only [Q_low, if_neg hx1, if_neg hy1]; exact hQ_mono hx hy hxy
  have hQ_low_int : Integrable Q_low D.law :=
    integrable_of_bound_ae_6 D Q_low (aesm_of_monotoneOn_6 D Q_low hQ_low_mono) 1 zero_le_one
      fun w hw => by rw [abs_of_nonneg (hQ_low_b w hw).1]; exact (hQ_low_b w hw).2
  let M_tot := ∫ w in Set.Icc D.lo θ1, (Q w - Q_low w) ∂D.law
  have hM_pos : 0 < M_tot := by
    have hun : Set.Icc D.lo θ1 = Set.Icc D.lo θ0 ∪ Set.Ioc θ0 θ1 := by
      ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt w θ0 with hle | hlt
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨hlt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hθ01.le⟩
        · exact ⟨hθ0.1.trans h1.le, h2⟩
    have hdisj : Disjoint (Set.Icc D.lo θ0) (Set.Ioc θ0 θ1) := by
      rw [Set.disjoint_iff_forall_ne]; rintro x hx _ hy rfl; linarith [hx.2, hy.1]
    have hdiff_int : Integrable (fun w => Q w - Q_low w) D.law := hQ_int.sub hQ_low_int
    have hnn1 : 0 ≤ ∫ w in Set.Icc D.lo θ0, (Q w - Q_low w) ∂D.law := by
      refine setIntegral_nonneg measurableSet_Icc fun w _ => ?_
      by_cases hw1 : w ≤ θ1 <;> simp [Q_low, hw1]
    have hpos2 : 0 < ∫ w in Set.Ioc θ0 θ1, (Q w - Q_low w) ∂D.law := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Set.Ioo θ0 θ1 ⊆ Function.support (fun w => Q w - Q_low w) ∩ Set.Ioc θ0 θ1 := by
          intro w hw
          have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hθ0.1.trans hw.1.le, hw.2.le.trans hθ1_icc.2⟩
          have hQw := hQ_mono hθ0 hw_icc hw.1.le
          have hpos : 0 < Q w - Q_low w := by
            simp only [Q_low, if_pos hw.2.le, min_eq_right (by linarith : Q θ0 - ε ≤ Q w)]
            linarith
          exact ⟨ne_of_gt hpos, hw.1, hw.2.le⟩
        exact (hpos_oo θ0 θ1 hθ0.1 hθ01 hθ1_icc.2).trans_le (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
        simp only [Q_low, if_pos hw.2]; exact sub_nonneg.mpr (min_le_left _ _)
      · exact hdiff_int.integrableOn
    dsimp [M_tot]
    rw [hun, setIntegral_union hdisj measurableSet_Ioc hdiff_int.integrableOn hdiff_int.integrableOn]
    linarith
  have hM_le : M_tot ≤ ε + (D.cdf θ1 - D.cdf θ0) := by
    have hun : Set.Icc D.lo θ1 = Set.Icc D.lo θ0 ∪ Set.Ioc θ0 θ1 := by
      ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt w θ0 with hle | hlt
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨hlt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hθ01.le⟩
        · exact ⟨hθ0.1.trans h1.le, h2⟩
    have hdisj : Disjoint (Set.Icc D.lo θ0) (Set.Ioc θ0 θ1) := by
      rw [Set.disjoint_iff_forall_ne]; rintro x hx _ hy rfl; linarith [hx.2, hy.1]
    have hdiff_int : Integrable (fun w => Q w - Q_low w) D.law := hQ_int.sub hQ_low_int
    dsimp [M_tot]
    rw [hun, setIntegral_union hdisj measurableSet_Ioc hdiff_int.integrableOn hdiff_int.integrableOn]
    have h1 : ∫ w in Set.Icc D.lo θ0, (Q w - Q_low w) ∂D.law ≤ ε := by
      calc ∫ w in Set.Icc D.lo θ0, (Q w - Q_low w) ∂D.law
          ≤ ∫ _ in Set.Icc D.lo θ0, ε ∂D.law := by
            refine setIntegral_mono_on hdiff_int.integrableOn (integrable_const ε |>.integrableOn)
              measurableSet_Icc fun w hw => ?_
            have hw1 : w ≤ θ1 := hw.2.trans hθ01.le
            have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw.1, hw.2.trans hθ0.2⟩
            have hQw : Q w ≤ Q θ0 := hQ_mono hw_icc hθ0 hw.2
            simp only [Q_low, if_pos hw1]
            rcases le_total (Q w) (Q θ0 - ε) with hle | hle
            · rw [min_eq_left hle]; linarith [hε_pos]
            · rw [min_eq_right hle]; linarith
        _ ≤ ε := by
            simp [Measure.real]
            exact mul_le_of_le_one_left hε_pos.le
              ((ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                (by simp [hlaw_univ]))
    have h2 : ∫ w in Set.Ioc θ0 θ1, (Q w - Q_low w) ∂D.law ≤ D.cdf θ1 - D.cdf θ0 := by
      have hdiff_law : (D.law (Set.Ioc θ0 θ1)).toReal = D.cdf θ1 - D.cdf θ0 := by
        have hsub : Set.Iic θ0 ⊆ Set.Iic θ1 := Set.Iic_subset_Iic.mpr hθ01.le
        have hdiff_eq : D.law (Set.Ioc θ0 θ1) = D.law (Set.Iic θ1) - D.law (Set.Iic θ0) := by
          rw [show Set.Ioc θ0 θ1 = Set.Iic θ1 \ Set.Iic θ0 by ext x; simp [Set.mem_Ioc]]
          exact measure_sdiff hsub measurableSet_Iic.nullMeasurableSet (measure_ne_top D.law _)
        rw [hdiff_eq, ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top D.law _)]
        rfl
      calc ∫ w in Set.Ioc θ0 θ1, (Q w - Q_low w) ∂D.law
          ≤ ∫ _ in Set.Ioc θ0 θ1, (1 : ℝ) ∂D.law := by
            refine setIntegral_mono_on hdiff_int.integrableOn (integrable_const 1 |>.integrableOn)
              measurableSet_Ioc fun w hw => ?_
            have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hθ0.1.trans hw.1.le, hw.2.trans hθ1_icc.2⟩
            linarith [(hQ_b w hw_icc).2, (hQ_low_b w hw_icc).1]
        _ = (D.law (Set.Ioc θ0 θ1)).toReal := by simp [Measure.real]
        _ = D.cdf θ1 - D.cdf θ0 := hdiff_law
    linarith
  let s := M_tot / C0_raw
  have hs_pos : 0 < s := div_pos hM_pos hC0_raw_pos
  have hs_s0 : s ≤ s0 := by
    have hM_half : M_tot ≤ s0 * C0_raw / 2 := by linarith
    rw [div_le_iff₀ hC0_raw_pos]
    linarith [mul_pos hs0_pos hC0_raw_pos]
  have hsC0 : s * C0_raw = M_tot := div_mul_cancel₀ M_tot hC0_raw_pos.ne'
  let Q_new : ℝ → ℝ := fun w => Q_low w + s * B w
  let U_new : ℝ → ℝ := formula2With_6 D η Q_new (U D.lo)
  have hBp := hB_props s ⟨hs_pos.le, hs_s0⟩
  have hQ_new_eq_low : ∀ w, w ≤ θ1_0 → Q_new w = Q_low w := fun w hw => by simp [Q_new, hB_zero w hw]
  have hQ_new_eq_bump : ∀ w, θ1 < w → Q_new w = Q w + s * B w := fun w hw => by
    simp [Q_new, hQ_low_eq_above w hw]
  have hQ_new_b : ∀ w ∈ Set.Icc D.lo D.hi, 0 ≤ Q_new w ∧ Q_new w ≤ 1 := fun w hw => by
    rcases le_or_gt w θ1_0 with hw10 | hw10
    · rw [hQ_new_eq_low w hw10]; exact hQ_low_b w hw
    · rw [hQ_new_eq_bump w (hθ1_lt_10.trans hw10)]; exact hBp.1 w hw
  have hQ_new_mono : MonotoneOn Q_new (Set.Icc D.lo D.hi) := by
    intro x hx y hy hxy
    rcases le_or_gt x θ1_0 with hx10 | hx10 <;> rcases le_or_gt y θ1_0 with hy10 | hy10
    · rw [hQ_new_eq_low x hx10, hQ_new_eq_low y hy10]; exact hQ_low_mono hx hy hxy
    · rw [hQ_new_eq_low x hx10, hQ_new_eq_bump y (hθ1_lt_10.trans hy10)]
      have h1 : Q_low x ≤ Q x := by by_cases hx1 : x ≤ θ1 <;> simp [Q_low, hx1]
      have h2 : Q x ≤ Q y := hQ_mono hx hy hxy
      have h3 : 0 ≤ s * B y := mul_nonneg hs_pos.le (hB_bd y hy).1
      linarith
    · exfalso; linarith
    · rw [hQ_new_eq_bump x (hθ1_lt_10.trans hx10), hQ_new_eq_bump y (hθ1_lt_10.trans hy10)]
      exact hBp.2.1 hx hy hxy
  have hQ_new_CIF : CIF D n k Q_new := by
    intro t ht
    rcases le_or_gt t θ0 with ht0 | h0t
    · have hB_t : ∫ w in Set.Icc t D.hi, B w ∂D.law = C0_raw := by
        have hun : Set.Icc t D.hi = Set.Ico t θ1_0 ∪ Set.Icc θ1_0 D.hi := by
          ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
          constructor
          · rintro ⟨h1, h2⟩
            rcases lt_or_ge w θ1_0 with hlt | hge
            · exact Or.inl ⟨h1, hlt⟩
            · exact Or.inr ⟨hge, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.le.trans h10_hi⟩
            · exact ⟨(ht0.trans hθ0_10.le).trans h1, h2⟩
        have hdisj : Disjoint (Set.Ico t θ1_0) (Set.Icc θ1_0 D.hi) := by
          rw [Set.disjoint_iff_forall_ne]; rintro a ha _ hb rfl; linarith [ha.2, hb.1]
        rw [hun, setIntegral_union hdisj measurableSet_Icc hB_int.integrableOn hB_int.integrableOn]
        have h0 : ∫ w in Set.Ico t θ1_0, B w ∂D.law = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun w hw => hB_zero w hw.2.le
        rw [h0, zero_add, ← hC0_raw_eq]
      have hQ_split : ∫ w in Set.Icc t D.hi, Q w ∂D.law - ∫ w in Set.Icc t D.hi, Q_low w ∂D.law =
          ∫ w in Set.Icc t θ1, (Q w - Q_low w) ∂D.law := by
        have hun : Set.Icc t D.hi = Set.Icc t θ1 ∪ Set.Ioc θ1 D.hi := by
          ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩
            rcases le_or_gt w θ1 with hle | hlt
            · exact Or.inl ⟨h1, hle⟩
            · exact Or.inr ⟨hlt, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hθ1_icc.2⟩
            · exact ⟨(ht0.trans hθ01.le).trans h1.le, h2⟩
        have hdisj : Disjoint (Set.Icc t θ1) (Set.Ioc θ1 D.hi) := by
          rw [Set.disjoint_iff_forall_ne]; rintro a ha _ hb rfl; linarith [ha.2, hb.1]
        have hdiff_int : Integrable (fun w => Q w - Q_low w) D.law := hQ_int.sub hQ_low_int
        rw [← integral_sub hQ_int.integrableOn hQ_low_int.integrableOn,
          hun, setIntegral_union hdisj measurableSet_Ioc
            hdiff_int.integrableOn hdiff_int.integrableOn]
        have h0 : ∫ w in Set.Ioc θ1 D.hi, (Q w - Q_low w) ∂D.law = 0 := by
          refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
          rw [hQ_low_eq_above w hw.1, sub_self]
        rw [h0, add_zero]
      have hM_split : M_tot - ∫ w in Set.Icc t θ1, (Q w - Q_low w) ∂D.law =
          ∫ w in Set.Ico D.lo t, (Q w - Q_low w) ∂D.law := by
        have hun : Set.Icc D.lo θ1 = Set.Ico D.lo t ∪ Set.Icc t θ1 := by
          ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
          constructor
          · rintro ⟨h1, h2⟩
            rcases lt_or_ge w t with hlt | hge
            · exact Or.inl ⟨h1, hlt⟩
            · exact Or.inr ⟨hge, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.le.trans (ht0.trans hθ01.le)⟩
            · exact ⟨ht.1.trans h1, h2⟩
        have hdisj : Disjoint (Set.Ico D.lo t) (Set.Icc t θ1) := by
          rw [Set.disjoint_iff_forall_ne]; rintro a ha _ hb rfl; linarith [ha.2, hb.1]
        have hdiff_int : Integrable (fun w => Q w - Q_low w) D.law := hQ_int.sub hQ_low_int
        dsimp [M_tot]
        rw [hun, setIntegral_union hdisj measurableSet_Icc
          hdiff_int.integrableOn hdiff_int.integrableOn]
        ring
      have hcum_diff : cumAlloc D Q_new t - cumAlloc D Q t =
          ∫ w in Set.Ico D.lo t, (Q w - Q_low w) ∂D.law := by
        have h1 : cumAlloc D Q_new t =
            ∫ w in Set.Icc t D.hi, Q_low w ∂D.law + s * ∫ w in Set.Icc t D.hi, B w ∂D.law := by
          simp only [cumAlloc, Q_new]
          rw [integral_add hQ_low_int.integrableOn (hB_int.integrableOn.const_mul s), integral_const_mul]
        simp only [cumAlloc] at h1 ⊢
        rw [h1, hB_t, hsC0]
        linarith [hQ_split, hM_split]
      linarith [h_cif_left t ⟨ht.1, ht0⟩]
    · have hle_cum : cumAlloc D Q_new t ≤ cumAlloc D (fun w => Q w + s * B w) t := by
        refine setIntegral_mono_on (hQ_low_int.add (hB_int.const_mul s)).integrableOn
          (hQ_int.add (hB_int.const_mul s)).integrableOn measurableSet_Icc fun w _ => ?_
        have h1 : Q_low w ≤ Q w := by by_cases hw1 : w ≤ θ1 <;> simp [Q_low, hw1]
        linarith
      exact hle_cum.trans (hBp.2.2 t ⟨h0t.le, ht.2⟩)
  have hIC_new : ICcond D η Q_new U_new :=
    formula2With_ICcond_6 D η hη Q_new (fun w hw => (hQ_new_b w hw).1) hQ_new_mono (U D.lo)
  have hadm_new : Admissible D η n k Q_new U_new := ⟨hQ_new_b, hQ_new_mono, hQ_new_CIF, hIC_new⟩
  have hU_le_Q_new : ∀ w ∈ Set.Icc D.lo D.hi, U w ≤ Q_new w := by
    intro w hw
    have hU_le_low : U w ≤ Q_low w := by
      by_cases hw1 : w ≤ θ1
      · simp only [Q_low, if_pos hw1]
        refine le_min (hU_le_Q w hw) ?_
        rcases le_or_gt w θ0 with hw0 | h0w
        · have hUw0 := (hU_lip w hw θ0 hθ0 hw0).1
          linarith only [hUw0, hU_le_Q θ0 hθ0, hε_ε0, hε0_eq]
        · have hw_b1 : w ∈ Set.Icc θ0 b1 := ⟨h0w.le, hw1.trans (hθ1_lt_10.le.trans h10_b1)⟩
          linarith only [hU_le_ε0 w hw_b1, hε_ε0]
      · simp only [Q_low, if_neg hw1]; exact hU_le_Q w hw
    have hB_nn : 0 ≤ s * B w := mul_nonneg hs_pos.le (hB_bd w hw).1
    dsimp [Q_new]; linarith
  have hU_le_new : ∀ t ∈ Set.Icc D.lo D.hi, U t ≤ U_new t := by
    intro t ht
    simp only [U_new, formula2With_6]
    refine le_min ?_ ?_
    · linarith [(hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) t ht ht.1).2]
    · refine le_csInf ⟨_, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw.1, hw.2.trans ht.2⟩
      linarith [hU_le_Q_new w hw_icc, (hU_lip w hw_icc t ht hw.2).2]
  have hU_cont_new : ContinuousOn U_new (Set.Icc D.lo D.hi) :=
    continuousOn_of_ICcond_6 D η hη Q_new U_new hIC_new
  have hQ_new_aesm : AEStronglyMeasurable Q_new D.law := aesm_of_monotoneOn_6 D Q_new hQ_new_mono
  have hQ_new_int : Integrable Q_new D.law :=
    integrable_of_bound_ae_6 D Q_new hQ_new_aesm 1 zero_le_one fun t ht => by
      rw [abs_of_nonneg (hQ_new_b t ht).1]; exact (hQ_new_b t ht).2
  have hU_aesm : AEStronglyMeasurable U D.law := aesm_of_continuousOn_6 D U hU_cont
  have hU_new_aesm : AEStronglyMeasurable U_new D.law := aesm_of_continuousOn_6 D U_new hU_cont_new
  have hU_bd : ∀ t ∈ Set.Icc D.lo D.hi, |U t| ≤ 1 := fun t ht => by
    have h1 : 0 ≤ U t := le_trans hU_lo_nn (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) t ht ht.1).1)
    rw [abs_of_nonneg h1]; exact (hU_le_Q t ht).trans (hQ_b t ht).2
  have hU_new_bd : ∀ t ∈ Set.Icc D.lo D.hi, |U_new t| ≤ 1 := fun t ht => by
    have h1 : 0 ≤ U_new t := le_trans hU_lo_nn (le_trans (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) t ht ht.1).1) (hU_le_new t ht))
    rw [abs_of_nonneg h1]; exact (hIC_new.2.1 t ht).trans (hQ_new_b t ht).2
  have hU_int : Integrable U D.law := integrable_of_bound_ae_6 D U hU_aesm 1 zero_le_one hU_bd
  have hU_new_int : Integrable U_new D.law := integrable_of_bound_ae_6 D U_new hU_new_aesm 1 zero_le_one hU_new_bd
  have hθ_int : ∀ (f : ℝ → ℝ), AEStronglyMeasurable f D.law → (∀ t ∈ Set.Icc D.lo D.hi, |f t| ≤ 1) →
      Integrable (fun t => α * t * f t) D.law := by
    intro f hf_aesm hf_bd
    have ha : AEStronglyMeasurable (fun t => α * t * f t) D.law :=
      ((continuous_const.mul continuous_id).aestronglyMeasurable).mul hf_aesm
    refine integrable_of_bound_ae_6 D _ ha (|α| * max |D.lo| |D.hi|) (by positivity) fun t ht => ?_
    rw [abs_mul, abs_mul]
    have hθ_bd : |t| ≤ max |D.lo| |D.hi| := by
      rw [abs_le]
      exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, ht.1],
        ht.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
    calc |α| * |t| * |f t| ≤ |α| * max |D.lo| |D.hi| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθ_bd (abs_nonneg _)) (hf_bd t ht) (abs_nonneg _) (by positivity)
      _ = |α| * max |D.lo| |D.hi| := mul_one _
  have hθQ_int := hθ_int Q hQ_aesm fun t ht => by rw [abs_of_nonneg (hQ_b t ht).1]; exact (hQ_b t ht).2
  have hθQ_new_int := hθ_int Q_new hQ_new_aesm fun t ht => by rw [abs_of_nonneg (hQ_new_b t ht).1]; exact (hQ_new_b t ht).2
  have ht_diff_int : Integrable (fun t => t * (Q_new t - Q t)) D.law := by
    have ha : AEStronglyMeasurable (fun t => t * (Q_new t - Q t)) D.law :=
      continuous_id.aestronglyMeasurable.mul (hQ_new_aesm.sub hQ_aesm)
    refine integrable_of_bound_ae_6 D _ ha (2 * max |D.lo| |D.hi|) (by positivity) fun t ht => ?_
    rw [abs_mul]
    have hθ_bd : |t| ≤ max |D.lo| |D.hi| := by
      rw [abs_le]
      exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, ht.1],
        ht.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
    have h2 : |Q_new t - Q t| ≤ 2 := by
      rw [abs_le]
      exact ⟨by linarith only [(hQ_new_b t ht).1, (hQ_b t ht).2], by linarith only [(hQ_new_b t ht).2, (hQ_b t ht).1]⟩
    calc |t| * |Q_new t - Q t| ≤ max |D.lo| |D.hi| * 2 :=
          mul_le_mul hθ_bd h2 (abs_nonneg _) (by positivity)
      _ = 2 * max |D.lo| |D.hi| := mul_comm _ _
  have hobj_sub : obj D α Q_new U_new - obj D α Q U =
      α * ∫ t, t * (Q_new t - Q t) ∂D.law + (1 - α) * ∫ t, (U_new t - U t) ∂D.law := by
    calc obj D α Q_new U_new - obj D α Q U
        = ∫ t, ((α * t * Q_new t + (1 - α) * U_new t) - (α * t * Q t + (1 - α) * U t)) ∂D.law :=
          (integral_sub (hθQ_new_int.add (hU_new_int.const_mul (1 - α)))
            (hθQ_int.add (hU_int.const_mul (1 - α)))).symm
      _ = ∫ t, (α * (t * (Q_new t - Q t)) + (1 - α) * (U_new t - U t)) ∂D.law := by
          refine integral_congr_ae (ae_of_all _ fun t => by ring)
      _ = ∫ t, α * (t * (Q_new t - Q t)) ∂D.law + ∫ t, (1 - α) * (U_new t - U t) ∂D.law :=
          integral_add (ht_diff_int.const_mul α) ((hU_new_int.sub hU_int).const_mul (1 - α))
      _ = α * ∫ t, t * (Q_new t - Q t) ∂D.law + (1 - α) * ∫ t, (U_new t - U t) ∂D.law := by
          rw [integral_const_mul, integral_const_mul]
  have hpos_U : 0 ≤ ∫ t, (U_new t - U t) ∂D.law := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hcompl] with t ht
    exact sub_nonneg.mpr (hU_le_new t ht)
  have hpos_tQ : 0 < ∫ t, t * (Q_new t - Q t) ∂D.law := by
    have hae_icc : ∫ t, t * (Q_new t - Q t) ∂D.law =
        ∫ t in Set.Icc D.lo D.hi, t * (Q_new t - Q t) ∂D.law := by
      rw [← setIntegral_univ]
      refine (setIntegral_congr_set ?_).symm
      rw [ae_eq_set]
      constructor
      · rw [Set.sdiff_univ, measure_empty]
      · rw [show Set.univ \ Set.Icc D.lo D.hi = (Set.Icc D.lo D.hi)ᶜ by ext; simp, hcompl]
    have hun : Set.Icc D.lo D.hi = Set.Icc D.lo θ1 ∪ Set.Ioc θ1 D.hi := by
      ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt w θ1 with hle | hlt
        · exact Or.inl ⟨h1, hle⟩
        · exact Or.inr ⟨hlt, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hθ1_icc.2⟩
        · exact ⟨hθ1_icc.1.trans h1.le, h2⟩
    have hdisj : Disjoint (Set.Icc D.lo θ1) (Set.Ioc θ1 D.hi) := by
      rw [Set.disjoint_iff_forall_ne]; rintro a ha _ hb rfl; linarith [ha.2, hb.1]
    rw [hae_icc, hun, setIntegral_union hdisj measurableSet_Ioc
      ht_diff_int.integrableOn ht_diff_int.integrableOn]
    have h_low_bound : - (θ1 * M_tot) ≤ ∫ t in Set.Icc D.lo θ1, t * (Q_new t - Q t) ∂D.law := by
      have h1 : ∫ t in Set.Icc D.lo θ1, t * (Q_new t - Q t) ∂D.law =
          - ∫ t in Set.Icc D.lo θ1, t * (Q t - Q_low t) ∂D.law := by
        have heq : ∫ t in Set.Icc D.lo θ1, t * (Q_new t - Q t) ∂D.law =
            ∫ t in Set.Icc D.lo θ1, (-(t * (Q t - Q_low t))) ∂D.law := by
          refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
          rw [hQ_new_eq_low t (ht.2.trans hθ1_lt_10.le)]; ring
        rw [heq, integral_neg]
      have h2 : ∫ t in Set.Icc D.lo θ1, t * (Q t - Q_low t) ∂D.law ≤ θ1 * M_tot := by
        calc ∫ t in Set.Icc D.lo θ1, t * (Q t - Q_low t) ∂D.law
            ≤ ∫ t in Set.Icc D.lo θ1, θ1 * (Q t - Q_low t) ∂D.law := by
              refine setIntegral_mono_on ?_ ((hQ_int.sub hQ_low_int).const_mul θ1 |>.integrableOn)
                measurableSet_Icc fun t ht => ?_
              · have ha : AEStronglyMeasurable (fun t => t * (Q t - Q_low t)) D.law :=
                  continuous_id.aestronglyMeasurable.mul (hQ_aesm.sub (aesm_of_monotoneOn_6 D Q_low hQ_low_mono))
                exact (integrable_of_bound_ae_6 D _ ha (2 * max |D.lo| |D.hi|) (by positivity) fun w hw => by
                  rw [abs_mul]
                  have hw_bd : |w| ≤ max |D.lo| |D.hi| := by
                    rw [abs_le]
                    exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, hw.1],
                      hw.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
                  have h2 : |Q w - Q_low w| ≤ 2 := by
                    rw [abs_le]
                    exact ⟨by linarith only [(hQ_b w hw).1, (hQ_low_b w hw).2], by linarith only [(hQ_b w hw).2, (hQ_low_b w hw).1]⟩
                  calc |w| * |Q w - Q_low w| ≤ max |D.lo| |D.hi| * 2 := mul_le_mul hw_bd h2 (abs_nonneg _) (by positivity)
                    _ = 2 * max |D.lo| |D.hi| := mul_comm _ _).integrableOn
              · have hnn : 0 ≤ Q t - Q_low t := by by_cases ht1 : t ≤ θ1 <;> simp [Q_low, ht1]
                exact mul_le_mul_of_nonneg_right ht.2 hnn
          _ = θ1 * M_tot := integral_const_mul _ _
      linarith
    have h_high_bound : θ1_0 * M_tot ≤ ∫ t in Set.Ioc θ1 D.hi, t * (Q_new t - Q t) ∂D.law := by
      have hun2 : Set.Ioc θ1 D.hi = Set.Ioc θ1 θ1_0 ∪ Set.Ioc θ1_0 D.hi := by
        ext w; simp only [Set.mem_Ioc, Set.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rcases le_or_gt w θ1_0 with hle | hlt
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨hlt, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans h10_hi⟩
          · exact ⟨hθ1_lt_10.trans h1, h2⟩
      have hdisj2 : Disjoint (Set.Ioc θ1 θ1_0) (Set.Ioc θ1_0 D.hi) := by
        rw [Set.disjoint_iff_forall_ne]; rintro a ha _ hb rfl; linarith [ha.2, hb.1]
      rw [hun2, setIntegral_union hdisj2 measurableSet_Ioc ht_diff_int.integrableOn ht_diff_int.integrableOn]
      have h0 : ∫ t in Set.Ioc θ1 θ1_0, t * (Q_new t - Q t) ∂D.law = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        rw [hQ_new_eq_bump t ht.1, add_sub_cancel_left, hB_zero t ht.2, mul_zero, mul_zero]
      have h1 : ∫ t in Set.Ioc θ1_0 D.hi, t * (Q_new t - Q t) ∂D.law =
          s * ∫ t in Set.Ioc θ1_0 D.hi, t * B t ∂D.law := by
        have heq : ∫ t in Set.Ioc θ1_0 D.hi, t * (Q_new t - Q t) ∂D.law =
            ∫ t in Set.Ioc θ1_0 D.hi, s * (t * B t) ∂D.law := by
          refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          rw [hQ_new_eq_bump t (hθ1_lt_10.trans ht.1)]; ring
        rw [heq, integral_const_mul]
      have h2 : θ1_0 * C0_raw ≤ ∫ t in Set.Ioc θ1_0 D.hi, t * B t ∂D.law := by
        have hae_oo_oc : Set.Ioo θ1_0 D.hi =ᵐ[D.law] Set.Ioc θ1_0 D.hi := by
          rw [ae_eq_set]
          constructor
          · rw [Set.sdiff_eq_empty.mpr Set.Ioo_subset_Ioc_self, measure_empty]
          · have hsub : Set.Ioc θ1_0 D.hi \ Set.Ioo θ1_0 D.hi ⊆ {D.hi} := by
              intro w ⟨hw1, hw2⟩
              simp only [Set.mem_Ioo, not_and, not_lt] at hw2
              have : w = D.hi := le_antisymm hw1.2 (hw2 hw1.1)
              simp [this]
            exact measure_mono_null hsub (hcount {D.hi} (Set.countable_singleton D.hi))
        have htB_int : Integrable (fun t => t * B t) D.law := by
          have ha : AEStronglyMeasurable (fun t => t * B t) D.law :=
            continuous_id.aestronglyMeasurable.mul hB_aesm
          exact integrable_of_bound_ae_6 D _ ha (max |D.lo| |D.hi|) (by positivity) fun w hw => by
            rw [abs_mul, abs_of_nonneg (hB_bd w hw).1]
            have hw_bd : |w| ≤ max |D.lo| |D.hi| := by
              rw [abs_le]
              exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, hw.1],
                hw.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
            calc |w| * B w ≤ max |D.lo| |D.hi| * 1 := mul_le_mul hw_bd (hB_bd w hw).2 (hB_bd w hw).1 (by positivity)
              _ = max |D.lo| |D.hi| := mul_one _
        rw [← setIntegral_congr_set hae_oo_oc]
        calc θ1_0 * C0_raw = ∫ t in Set.Ioo θ1_0 D.hi, θ1_0 * B t ∂D.law := by
              rw [integral_const_mul]
          _ ≤ ∫ t in Set.Ioo θ1_0 D.hi, t * B t ∂D.law := by
              refine setIntegral_mono_on (hB_int.const_mul θ1_0 |>.integrableOn) htB_int.integrableOn
                measurableSet_Ioo fun t ht => ?_
              exact mul_le_mul_of_nonneg_right ht.1.le (hB_bd t ⟨h10_icc.1.trans ht.1.le, ht.2.le⟩).1
      rw [h0, h1, zero_add]
      calc θ1_0 * M_tot = s * (θ1_0 * C0_raw) := by rw [← hsC0]; ring
        _ ≤ s * ∫ t in Set.Ioc θ1_0 D.hi, t * B t ∂D.law := mul_le_mul_of_nonneg_left h2 hs_pos.le
    have hdiff_pos : 0 < (θ1_0 - θ1) * M_tot := mul_pos (sub_pos.mpr hθ1_lt_10) hM_pos
    linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlt_obj : obj D α Q U < obj D α Q_new U_new := by
    have : 0 < obj D α Q_new U_new - obj D α Q U := by
      rw [hobj_sub]
      have h1 : 0 < α * ∫ t, t * (Q_new t - Q t) ∂D.law := mul_pos hα.1 hpos_tQ
      have h2 : 0 ≤ (1 - α) * ∫ t, (U_new t - U t) ∂D.law := mul_nonneg h1α.le hpos_U
      linarith
    linarith
  linarith [hopt.2 Q_new U_new hadm_new]

private lemma partA_caseA_6
    (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ)
    (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U)
    (hU_cont : ContinuousOn U (Set.Icc D.lo D.hi)) (hU_lo_nn : 0 ≤ U D.lo)
    (hQ_aesm : AEStronglyMeasurable Q D.law) (hQ_int : Integrable Q D.law)
    (hcumQ_cont : ContinuousOn (cumAlloc D Q) (Set.Icc D.lo D.hi))
    (hcumQE_cont : ContinuousOn (cumAlloc D (QE D n k)) (Set.Icc D.lo D.hi))
    (θ0 : ℝ) (hθ0 : θ0 ∈ Set.Icc D.lo D.hi)
    (θ1_0 : ℝ) (hθ0_10 : θ0 < θ1_0) (h10_icc : θ1_0 ∈ Set.Icc D.lo D.hi)
    (B : ℝ → ℝ) (s0 : ℝ) (hs0_pos : 0 < s0)
    (hB_bd : ∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ B t ∧ B t ≤ 1)
    (hB_props : ∀ s ∈ Set.Icc 0 s0,
      (∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ Q t + s * B t ∧ Q t + s * B t ≤ 1) ∧
      MonotoneOn (fun t => Q t + s * B t) (Set.Icc D.lo D.hi) ∧
      ∀ t ∈ Set.Icc θ0 D.hi, cumAlloc D (fun w => Q w + s * B w) t ≤ cumAlloc D (QE D n k) t)
    (hB_aesm : AEStronglyMeasurable B D.law)
    (hC0_raw_pos : 0 < ∫ t in Set.Ioo θ1_0 D.hi, B t ∂D.law)
    (hB_int : Integrable B D.law)
    (hleft_empty : ¬ ({ t ∈ Set.Icc D.lo θ0 | cumAlloc D Q t = cumAlloc D (QE D n k) t } : Set ℝ).Nonempty) :
    False := by
  rcases hopt.1 with ⟨hQ_b, hQ_mono, hCIF, hIC⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, hIC3⟩
  rcases law_props_6 D with ⟨hlaw_univ, hcompl, _, _⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  set C0_raw := ∫ t in Set.Ioo θ1_0 D.hi, B t ∂D.law
  let S_tie_left : Set ℝ := { t ∈ Set.Icc D.lo θ0 | cumAlloc D Q t = cumAlloc D (QE D n k) t }
  have hlt_left : ∀ t ∈ Set.Icc D.lo θ0, cumAlloc D Q t < cumAlloc D (QE D n k) t := by
    intro t ht
    refine lt_of_le_of_ne (hCIF t ⟨ht.1, ht.2.trans hθ0.2⟩) (fun heq => hleft_empty ⟨t, ht, heq⟩)
  have hex_mL : ∃ mL : ℝ, 0 < mL ∧
      ∀ t ∈ Set.Icc D.lo θ0, mL ≤ cumAlloc D (QE D n k) t - cumAlloc D Q t := by
    have hsub : Set.Icc D.lo θ0 ⊆ Set.Icc D.lo D.hi := Set.Icc_subset_Icc le_rfl hθ0.2
    have hc := (hcumQE_cont.sub hcumQ_cont).mono hsub
    obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨D.lo, le_rfl, hθ0.1⟩ hc
    refine ⟨cumAlloc D (QE D n k) t_min - cumAlloc D Q t_min, ?_, fun t ht => ht_min ht⟩
    linarith only [hlt_left t_min ht_min_mem]
  obtain ⟨mL, hmL_pos, hmL_le⟩ := hex_mL
  let s := min s0 mL
  have hs_pos : 0 < s := lt_min hs0_pos hmL_pos
  have hs_s0 : s ≤ s0 := min_le_left _ _
  have hs_mL : s ≤ mL := min_le_right _ _
  let Q_new : ℝ → ℝ := fun t => Q t + s * B t
  let U_new : ℝ → ℝ := formula2With_6 D η Q_new (U D.lo)
  have hBp := hB_props s ⟨hs_pos.le, hs_s0⟩
  have hQ_new_b := hBp.1
  have hQ_new_mono := hBp.2.1
  have hQ_new_CIF : CIF D n k Q_new := by
    intro t ht
    rcases le_or_gt t θ0 with ht0 | h0t
    · have hdiff : cumAlloc D Q_new t - cumAlloc D Q t ≤ s := by
        have hsum : cumAlloc D Q_new t = cumAlloc D Q t + s * ∫ w in Set.Icc t D.hi, B w ∂D.law := by
          simp only [cumAlloc, Q_new]
          rw [integral_add hQ_int.integrableOn (hB_int.integrableOn.const_mul s), integral_const_mul]
        rw [hsum, add_sub_cancel_left]
        have hI : ∫ w in Set.Icc t D.hi, B w ∂D.law ≤ 1 := by
          calc ∫ w in Set.Icc t D.hi, B w ∂D.law
              ≤ ∫ _ in Set.Icc t D.hi, (1 : ℝ) ∂D.law :=
                setIntegral_mono_on hB_int.integrableOn (integrable_const 1 |>.integrableOn)
                  measurableSet_Icc fun w hw => (hB_bd w ⟨ht.1.trans hw.1, hw.2⟩).2
            _ ≤ 1 := by
                simp [Measure.real]
                exact (ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                  (by simp [hlaw_univ])
        nlinarith only [hs_pos.le, hI]
      have hm_t := hmL_le t ⟨ht.1, ht0⟩
      linarith only [hdiff, hm_t, hs_mL]
    · exact hBp.2.2 t ⟨h0t.le, ht.2⟩
  have hIC_new : ICcond D η Q_new U_new :=
    formula2With_ICcond_6 D η hη Q_new (fun t ht => (hQ_new_b t ht).1) hQ_new_mono (U D.lo)
  have hadm_new : Admissible D η n k Q_new U_new := ⟨hQ_new_b, hQ_new_mono, hQ_new_CIF, hIC_new⟩
  have hU_le_new : ∀ t ∈ Set.Icc D.lo D.hi, U t ≤ U_new t := by
    intro t ht
    simp only [U_new, formula2With_6]
    refine le_min ?_ ?_
    · linarith only [(hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) t ht ht.1).2]
    · refine le_csInf ⟨_, ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw.1, hw.2.trans ht.2⟩
      have hUw := hU_le_Q w hw_icc
      have hlip_wt := (hU_lip w hw_icc t ht hw.2).2
      have hQw_new : Q w ≤ Q_new w := by
        have : 0 ≤ s * B w := mul_nonneg hs_pos.le (hB_bd w hw_icc).1
        dsimp [Q_new]; linarith only [this]
      linarith only [hUw, hlip_wt, hQw_new]
  have hU_cont_new : ContinuousOn U_new (Set.Icc D.lo D.hi) :=
    continuousOn_of_ICcond_6 D η hη Q_new U_new hIC_new
  have hQ_new_aesm : AEStronglyMeasurable Q_new D.law := aesm_of_monotoneOn_6 D Q_new hQ_new_mono
  have hQ_new_int : Integrable Q_new D.law :=
    integrable_of_bound_ae_6 D Q_new hQ_new_aesm 1 zero_le_one fun t ht => by
      rw [abs_of_nonneg (hQ_new_b t ht).1]; exact (hQ_new_b t ht).2
  have hU_aesm : AEStronglyMeasurable U D.law := aesm_of_continuousOn_6 D U hU_cont
  have hU_new_aesm : AEStronglyMeasurable U_new D.law := aesm_of_continuousOn_6 D U_new hU_cont_new
  have hU_bd : ∀ t ∈ Set.Icc D.lo D.hi, |U t| ≤ 1 := fun t ht => by
    have h1 : 0 ≤ U t := le_trans hU_lo_nn (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) t ht ht.1).1)
    rw [abs_of_nonneg h1]; exact (hU_le_Q t ht).trans (hQ_b t ht).2
  have hU_new_bd : ∀ t ∈ Set.Icc D.lo D.hi, |U_new t| ≤ 1 := fun t ht => by
    have h1 : 0 ≤ U_new t := le_trans hU_lo_nn (le_trans (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) t ht ht.1).1) (hU_le_new t ht))
    rw [abs_of_nonneg h1]; exact (hIC_new.2.1 t ht).trans (hQ_new_b t ht).2
  have hU_int : Integrable U D.law := integrable_of_bound_ae_6 D U hU_aesm 1 zero_le_one hU_bd
  have hU_new_int : Integrable U_new D.law := integrable_of_bound_ae_6 D U_new hU_new_aesm 1 zero_le_one hU_new_bd
  have hθ_int : ∀ (f : ℝ → ℝ), AEStronglyMeasurable f D.law → (∀ t ∈ Set.Icc D.lo D.hi, |f t| ≤ 1) →
      Integrable (fun t => α * t * f t) D.law := by
    intro f hf_aesm hf_bd
    have ha : AEStronglyMeasurable (fun t => α * t * f t) D.law :=
      ((continuous_const.mul continuous_id).aestronglyMeasurable).mul hf_aesm
    refine integrable_of_bound_ae_6 D _ ha (|α| * max |D.lo| |D.hi|) (by positivity) fun t ht => ?_
    rw [abs_mul, abs_mul]
    have hθ_bd : |t| ≤ max |D.lo| |D.hi| := by
      rw [abs_le]
      exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, ht.1],
        ht.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
    calc |α| * |t| * |f t| ≤ |α| * max |D.lo| |D.hi| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθ_bd (abs_nonneg _)) (hf_bd t ht) (abs_nonneg _) (by positivity)
      _ = |α| * max |D.lo| |D.hi| := mul_one _
  have hθQ_int := hθ_int Q hQ_aesm fun t ht => by rw [abs_of_nonneg (hQ_b t ht).1]; exact (hQ_b t ht).2
  have hθQ_new_int := hθ_int Q_new hQ_new_aesm fun t ht => by rw [abs_of_nonneg (hQ_new_b t ht).1]; exact (hQ_new_b t ht).2
  have htB_int : Integrable (fun t => t * B t) D.law := by
    have ha : AEStronglyMeasurable (fun t => t * B t) D.law :=
      continuous_id.aestronglyMeasurable.mul hB_aesm
    refine integrable_of_bound_ae_6 D _ ha (max |D.lo| |D.hi|) (by positivity) fun t ht => ?_
    rw [abs_mul, abs_of_nonneg (hB_bd t ht).1]
    have hθ_bd : |t| ≤ max |D.lo| |D.hi| := by
      rw [abs_le]
      exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, ht.1],
        ht.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
    calc |t| * B t ≤ max |D.lo| |D.hi| * 1 := mul_le_mul hθ_bd (hB_bd t ht).2 (hB_bd t ht).1 (by positivity)
      _ = max |D.lo| |D.hi| := mul_one _
  have hobj_sub : obj D α Q_new U_new - obj D α Q U =
      α * s * ∫ t, t * B t ∂D.law + (1 - α) * ∫ t, (U_new t - U t) ∂D.law := by
    calc obj D α Q_new U_new - obj D α Q U
        = ∫ t, ((α * t * Q_new t + (1 - α) * U_new t) - (α * t * Q t + (1 - α) * U t)) ∂D.law :=
          (integral_sub (hθQ_new_int.add (hU_new_int.const_mul (1 - α)))
            (hθQ_int.add (hU_int.const_mul (1 - α)))).symm
      _ = ∫ t, (α * s * (t * B t) + (1 - α) * (U_new t - U t)) ∂D.law := by
          refine integral_congr_ae (ae_of_all _ fun t => by dsimp [Q_new]; ring)
      _ = ∫ t, α * s * (t * B t) ∂D.law + ∫ t, (1 - α) * (U_new t - U t) ∂D.law :=
          integral_add (htB_int.const_mul (α * s)) ((hU_new_int.sub hU_int).const_mul (1 - α))
      _ = α * s * ∫ t, t * B t ∂D.law + (1 - α) * ∫ t, (U_new t - U t) ∂D.law := by
          rw [integral_const_mul, integral_const_mul]
  have hpos_U : 0 ≤ ∫ t, (U_new t - U t) ∂D.law := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_iff.mpr hcompl] with t ht
    exact sub_nonneg.mpr (hU_le_new t ht)
  have hpos_tB : 0 < ∫ t, t * B t ∂D.law := by
    have hnn : 0 ≤ᵐ[D.law] (fun t => t * B t) := by
      filter_upwards [ae_iff.mpr hcompl] with t ht
      exact mul_nonneg (D.lo_nonneg.trans ht.1) (hB_bd t ht).1
    have hle_tot : (∫ t in Set.Ioo θ1_0 D.hi, t * B t ∂D.law) ≤ ∫ t, t * B t ∂D.law :=
      setIntegral_le_integral htB_int hnn
    have h10_pos : 0 < θ1_0 := lt_of_le_of_lt (D.lo_nonneg.trans hθ0.1) hθ0_10
    have hlow_pos : θ1_0 * C0_raw ≤ ∫ t in Set.Ioo θ1_0 D.hi, t * B t ∂D.law := by
      calc θ1_0 * C0_raw = ∫ t in Set.Ioo θ1_0 D.hi, θ1_0 * B t ∂D.law := by
            rw [integral_const_mul]
        _ ≤ ∫ t in Set.Ioo θ1_0 D.hi, t * B t ∂D.law := by
            refine setIntegral_mono_on (hB_int.const_mul θ1_0 |>.integrableOn) htB_int.integrableOn
              measurableSet_Ioo fun t ht => ?_
            exact mul_le_mul_of_nonneg_right ht.1.le (hB_bd t ⟨h10_icc.1.trans ht.1.le, ht.2.le⟩).1
    have hmul_pos : 0 < θ1_0 * C0_raw := mul_pos h10_pos hC0_raw_pos
    linarith only [hle_tot, hlow_pos, hmul_pos]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlt_obj : obj D α Q U < obj D α Q_new U_new := by
    have : 0 < obj D α Q_new U_new - obj D α Q U := by
      rw [hobj_sub]
      have h1 : 0 < α * s * ∫ t, t * B t ∂D.law := mul_pos (mul_pos hα.1 hs_pos) hpos_tB
      have h2 : 0 ≤ (1 - α) * ∫ t, (U_new t - U t) ∂D.law := mul_nonneg h1α.le hpos_U
      linarith only [h1, h2]
    linarith only [this]
  linarith only [hlt_obj, hopt.2 Q_new U_new hadm_new]

private lemma partA_6 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ)
    (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U)
    (θ0 : ℝ) (hθ0 : θ0 ∈ Set.Icc D.lo D.hi)
    (hslack : cumAlloc D Q θ0 - cumAlloc D (QE D n k) θ0 < 0) :
    U θ0 = Q θ0 := by
  rcases hopt.1 with ⟨hQ_b, hQ_mono, hCIF, hIC⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, hIC3⟩
  rcases QE_props_6 D n k hk hkn with ⟨hQE_cont, hQE_b, hQE_lo, hQE_hi, hQE_strict⟩
  rcases law_props_6 D with ⟨hlaw_univ, hcompl, hcount, hpos_oo⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  have hU_cont : ContinuousOn U (Set.Icc D.lo D.hi) :=
    continuousOn_of_ICcond_6 D η hη Q U ⟨hU_lip, hU_le_Q, hIC3⟩
  have hU_lo_nn : 0 ≤ U D.lo := opt_U_lo_nonneg_6 D η α hη hα n k Q U hopt
  have hQ_aesm : AEStronglyMeasurable Q D.law := aesm_of_monotoneOn_6 D Q hQ_mono
  have hQ_int : Integrable Q D.law :=
    integrable_of_bound_ae_6 D Q hQ_aesm 1 zero_le_one fun θ hθ => by
      rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2
  have hQE_int : Integrable (QE D n k) D.law :=
    integrable_of_bound_ae_6 D (QE D n k) (aesm_of_continuousOn_6 D (QE D n k) hQE_cont)
      1 zero_le_one fun θ hθ => by rw [abs_of_nonneg (hQE_b θ hθ).1]; exact (hQE_b θ hθ).2
  rcases cumAlloc_props_6 D Q hQ_int 1 zero_le_one
    (fun θ hθ => by rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2) with
    ⟨hcumQ_hi, hcumQ_sub, hcumQ_cont⟩
  rcases cumAlloc_props_6 D (QE D n k) hQE_int 1 zero_le_one
    (fun θ hθ => by rw [abs_of_nonneg (hQE_b θ hθ).1]; exact (hQE_b θ hθ).2) with
    ⟨hcumQE_hi, hcumQE_sub, hcumQE_cont⟩
  have hθ0_lt_hi : θ0 < D.hi := lt_of_le_of_ne hθ0.2 (fun heq => by
    rw [heq, hcumQ_hi, hcumQE_hi] at hslack; linarith)
  by_contra hne
  have hlt_UQ : U θ0 < Q θ0 := lt_of_le_of_ne (hU_le_Q θ0 hθ0) hne
  set ε0 := (Q θ0 - U θ0) / 2
  have hε0_pos : 0 < ε0 := by positivity
  -- Pick θ1_0 > θ0 so U ≤ Q θ0 - ε0 and cumAlloc Q < cumAlloc QE on [θ0, θ1_0]
  have hU_near : ∃ b1, θ0 < b1 ∧ b1 ≤ D.hi ∧ ∀ t ∈ Set.Icc θ0 b1, U t ≤ Q θ0 - ε0 := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hU_cont θ0 hθ0 (ε0 / 2) (by linarith)
    refine ⟨min D.hi (θ0 + δ / 2), lt_min hθ0_lt_hi (by linarith), min_le_left _ _, fun t ht => ?_⟩
    have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨hθ0.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
    have hdist : dist t θ0 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right D.hi (θ0 + δ / 2)]
    have hd := hδ t ht_icc hdist
    rw [Real.dist_eq, abs_lt] at hd
    dsimp only [ε0] at hd ⊢
    linarith
  obtain ⟨b1, hθ0b1, hb1hi, hU_le_ε0⟩ := hU_near
  have hcum_near : ∃ θ1_0, θ0 < θ1_0 ∧ θ1_0 ≤ b1 ∧
      ∀ t ∈ Set.Icc θ0 θ1_0, cumAlloc D Q t < cumAlloc D (QE D n k) t := by
    have hc : ContinuousOn (fun t => cumAlloc D (QE D n k) t - cumAlloc D Q t) (Set.Icc D.lo D.hi) :=
      hcumQE_cont.sub hcumQ_cont
    set g0 := cumAlloc D (QE D n k) θ0 - cumAlloc D Q θ0
    have hg0_pos : 0 < g0 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hc θ0 hθ0 (g0 / 2) (by linarith)
    refine ⟨min b1 (θ0 + δ / 2), lt_min hθ0b1 (by linarith), min_le_left _ _, fun t ht => ?_⟩
    have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨hθ0.1.trans ht.1, ht.2.trans ((min_le_left _ _).trans hb1hi)⟩
    have hdist : dist t θ0 < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right b1 (θ0 + δ / 2)]
    have hd := hδ t ht_icc hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨θ1_0, hθ0_10, h10_b1, hcum_10⟩ := hcum_near
  have h10_hi : θ1_0 ≤ D.hi := h10_b1.trans hb1hi
  have h10_icc : θ1_0 ∈ Set.Icc D.lo D.hi := ⟨hθ0.1.trans hθ0_10.le, h10_hi⟩
  -- Define t* := sInf { t ∈ [θ1_0, D.hi] | cumAlloc Q t = cumAlloc QE t }
  let S_tie : Set ℝ := { t ∈ Set.Icc θ1_0 D.hi | cumAlloc D Q t = cumAlloc D (QE D n k) t }
  have hS_ne : S_tie.Nonempty := ⟨D.hi, ⟨h10_hi, le_rfl⟩, by rw [hcumQ_hi, hcumQE_hi]⟩
  have hS_bdd : BddBelow S_tie := ⟨θ1_0, fun t ht => ht.1.1⟩
  have hS_closed : IsClosed S_tie := by
    have hsub : Set.Icc θ1_0 D.hi ⊆ Set.Icc D.lo D.hi := Set.Icc_subset_Icc h10_icc.1 le_rfl
    have hc := (hcumQ_cont.sub hcumQE_cont).mono hsub
    have hpre : S_tie = Set.Icc θ1_0 D.hi ∩ (fun t => cumAlloc D Q t - cumAlloc D (QE D n k) t) ⁻¹' {0} := by
      ext t; simp [S_tie, sub_eq_zero]
    rw [hpre]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let t_star := sInf S_tie
  have ht_star_mem : t_star ∈ S_tie := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_star_icc : t_star ∈ Set.Icc D.lo D.hi := ⟨h10_icc.1.trans ht_star_mem.1.1, ht_star_mem.1.2⟩
  have h10_lt_star : θ1_0 < t_star := lt_of_le_of_ne ht_star_mem.1.1 (fun heq => by
    have h := hcum_10 θ1_0 ⟨hθ0_10.le, le_rfl⟩
    have h2 := ht_star_mem.2
    rw [← heq] at h2
    rw [h2] at h
    exact lt_irrefl _ h)
  have hcum_lt_before : ∀ t ∈ Set.Ico θ0 t_star, cumAlloc D Q t < cumAlloc D (QE D n k) t := by
    intro t ht
    rcases le_or_gt t θ1_0 with hle | hlt
    · exact hcum_10 t ⟨ht.1, hle⟩
    · refine lt_of_le_of_ne (hCIF t ⟨hθ0.1.trans ht.1, ht.2.le.trans ht_star_mem.1.2⟩) (fun heq => ?_)
      have htS : t ∈ S_tie := ⟨⟨hlt.le, ht.2.le.trans ht_star_mem.1.2⟩, heq⟩
      linarith [csInf_le hS_bdd htS, ht.2]
  -- Find z ∈ (θ1_0, t_star) with Q z < QE z
  have hex_z : ∃ z ∈ Set.Ioo θ1_0 t_star, Q z < QE D n k z := by
    have h_diff_pos : 0 < ∫ t in Set.Ioo θ1_0 t_star, (QE D n k t - Q t) ∂D.law := by
      rw [integral_sub hQE_int.integrableOn hQ_int.integrableOn,
        ← hcumQE_sub θ1_0 h10_icc t_star ht_star_icc h10_lt_star.le,
        ← hcumQ_sub θ1_0 h10_icc t_star ht_star_icc h10_lt_star.le]
      have h1 := hcum_10 θ1_0 ⟨hθ0_10.le, le_rfl⟩
      linarith [ht_star_mem.2]
    by_contra hnot; push Not at hnot
    have hle0 : ∫ t in Set.Ioo θ1_0 t_star, (QE D n k t - Q t) ∂D.law ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Ioo fun t ht => ?_
      exact sub_nonpos.mpr (hnot t ht)
    linarith
  obtain ⟨z, hz_oo, hz_lt⟩ := hex_z
  have hz_icc : z ∈ Set.Icc D.lo D.hi := ⟨h10_icc.1.trans hz_oo.1.le, hz_oo.2.le.trans ht_star_icc.2⟩
  -- Construct bump B : ℝ → ℝ supported on (θ1_0, D.hi] and s0 > 0, C0 > 0
  -- Using helper existential so both cases feed cleanly into one perturbation argument
  have hbump : ∃ B : ℝ → ℝ, ∃ s0 : ℝ, 0 < s0 ∧ s0 ≤ 1 ∧
      (∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ B t ∧ B t ≤ 1) ∧
      (∀ t, t ≤ θ1_0 → B t = 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) s0,
        (∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ Q t + s * B t ∧ Q t + s * B t ≤ 1) ∧
        MonotoneOn (fun t => Q t + s * B t) (Set.Icc D.lo D.hi) ∧
        (∀ t ∈ Set.Icc θ0 D.hi, cumAlloc D (fun w => Q w + s * B w) t ≤ cumAlloc D (QE D n k) t)) ∧
      AEStronglyMeasurable B D.law ∧
      0 < ∫ t in Set.Ioo θ1_0 D.hi, B t ∂D.law := by
    have hmin_gap : ∀ d : ℝ, θ0 ≤ d → d < t_star →
        ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc θ0 d, m ≤ cumAlloc D (QE D n k) t - cumAlloc D Q t := by
      intro d hd hd_lt
      have hsub : Set.Icc θ0 d ⊆ Set.Icc D.lo D.hi := Set.Icc_subset_Icc hθ0.1 (hd_lt.le.trans ht_star_icc.2)
      have hc : ContinuousOn (fun t => cumAlloc D (QE D n k) t - cumAlloc D Q t) (Set.Icc θ0 d) :=
        (hcumQE_cont.sub hcumQ_cont).mono hsub
      obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨θ0, le_rfl, hd⟩ hc
      refine ⟨cumAlloc D (QE D n k) t_min - cumAlloc D Q t_min, ?_, fun t ht => ht_min ht⟩
      have := hcum_lt_before t_min ⟨ht_min_mem.1, ht_min_mem.2.trans_lt hd_lt⟩
      linarith
    by_cases hcase : ∃ b ∈ Set.Ioo z t_star, Q z < Q b
    · obtain ⟨b, hb_oo, hQzb⟩ := hcase
      have hb_icc : b ∈ Set.Icc D.lo D.hi := ⟨hz_icc.1.trans hb_oo.1.le, hb_oo.2.le.trans ht_star_icc.2⟩
      obtain ⟨m, hm_pos, hm_le⟩ := hmin_gap b (hθ0_10.le.trans (hz_oo.1.le.trans hb_oo.1.le)) hb_oo.2
      let B : ℝ → ℝ := fun t => if t ∈ Set.Ioo θ1_0 b then Q b - Q t else 0
      have hB_eq_ind : B = (Set.Ioo θ1_0 b).indicator (fun w => Q b - Q w) := by
        ext w; dsimp only [B]
        by_cases hw : w ∈ Set.Ioo θ1_0 b
        · rw [if_pos hw, Set.indicator_of_mem hw]
        · rw [if_neg hw, Set.indicator_of_notMem hw]
      have hB_aesm : AEStronglyMeasurable B D.law := by
        rw [hB_eq_ind]
        exact ((aesm_of_continuousOn_6 D (fun _ => Q b) continuousOn_const).sub hQ_aesm).indicator
          measurableSet_Ioo
      have hB_bd : ∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ B t ∧ B t ≤ 1 := by
        intro t ht
        by_cases htb : t ∈ Set.Ioo θ1_0 b
        · simp only [B, if_pos htb]
          exact ⟨sub_nonneg.mpr (hQ_mono ht hb_icc htb.2.le),
            by linarith [(hQ_b b hb_icc).2, (hQ_b t ht).1]⟩
        · simp only [B, if_neg htb]; norm_num
      have hB_int : Integrable B D.law :=
        integrable_of_bound_ae_6 D B hB_aesm 1 zero_le_one fun w hw => by
          rw [abs_of_nonneg (hB_bd w hw).1]; exact (hB_bd w hw).2
      refine ⟨B, min 1 m, lt_min zero_lt_one hm_pos, min_le_left _ _, hB_bd, ?_, ?_, hB_aesm, ?_⟩
      · intro t ht
        have : t ∉ Set.Ioo θ1_0 b := fun h => not_lt.mpr ht h.1
        simp only [B, if_neg this]
      · intro s hs
        have hs1 : s ≤ 1 := hs.2.trans (min_le_left _ _)
        have hsm : s ≤ m := hs.2.trans (min_le_right _ _)
        refine ⟨fun t ht => ?_, fun x hx y hy hxy => ?_, fun t ht => ?_⟩
        · by_cases htb : t ∈ Set.Ioo θ1_0 b
          · simp only [B, if_pos htb]
            have h1 : Q t + s * (Q b - Q t) = (1 - s) * Q t + s * Q b := by ring
            rw [h1]
            exact ⟨by nlinarith [hs.1, (hQ_b t ht).1, (hQ_b b hb_icc).1],
              by nlinarith [hs.1, (hQ_b t ht).2, (hQ_b b hb_icc).2]⟩
          · simp only [B, if_neg htb, mul_zero, add_zero]
            exact hQ_b t ht
        · by_cases hxb : x ∈ Set.Ioo θ1_0 b <;> by_cases hyb : y ∈ Set.Ioo θ1_0 b
          · simp only [B, if_pos hxb, if_pos hyb]
            have : (Q x + s * (Q b - Q x)) ≤ Q y + s * (Q b - Q y) ↔
                (1 - s) * Q x ≤ (1 - s) * Q y := by constructor <;> intro h <;> linarith
            rw [this]
            exact mul_le_mul_of_nonneg_left (hQ_mono hx hy hxy) (sub_nonneg.mpr hs1)
          · simp only [B, if_pos hxb, if_neg hyb, mul_zero, add_zero]
            have hby : b ≤ y := by
              by_contra hlt; push Not at hlt
              exact hyb ⟨hxb.1.trans_le hxy, hlt⟩
            have hQxb := hQ_mono hx hb_icc hxb.2.le
            have hQby := hQ_mono hb_icc hy hby
            nlinarith [hs.1]
          · simp only [B, if_neg hxb, if_pos hyb, mul_zero, add_zero]
            have hx10 : x ≤ θ1_0 := by
              by_contra hlt; push Not at hlt
              exact hxb ⟨hlt, hxy.trans_lt hyb.2⟩
            have hQx10 := hQ_mono hx hy hxy
            have hQxb := hQ_mono hx hb_icc (hx10.trans (hz_oo.1.le.trans hb_oo.1.le))
            nlinarith [hs.1]
          · simp only [B, if_neg hxb, if_neg hyb, mul_zero, add_zero]
            exact hQ_mono hx hy hxy
        · rcases le_or_gt b t with hbt | htb
          · have heq : cumAlloc D (fun w => Q w + s * B w) t = cumAlloc D Q t := by
              refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
              have hnot : w ∉ Set.Ioo θ1_0 b := fun h => by linarith [h.2, hbt, hw.1]
              simp only [B, if_neg hnot, mul_zero, add_zero]
            rw [heq]; exact hCIF t ⟨hθ0.1.trans ht.1, ht.2⟩
          · have hdiff_le : cumAlloc D (fun w => Q w + s * B w) t - cumAlloc D Q t ≤ s := by
              have hsum : cumAlloc D (fun w => Q w + s * B w) t =
                  cumAlloc D Q t + s * ∫ w in Set.Icc t D.hi, B w ∂D.law := by
                simp only [cumAlloc]
                rw [integral_add hQ_int.integrableOn (hB_int.integrableOn.const_mul s),
                  integral_const_mul]
              rw [hsum, add_sub_cancel_left]
              have hI : ∫ w in Set.Icc t D.hi, B w ∂D.law ≤ 1 := by
                calc ∫ w in Set.Icc t D.hi, B w ∂D.law
                    ≤ ∫ _ in Set.Icc t D.hi, (1 : ℝ) ∂D.law := by
                      refine setIntegral_mono_on hB_int.integrableOn (integrable_const 1 |>.integrableOn)
                        measurableSet_Icc fun w hw => ?_
                      exact (hB_bd w ⟨hθ0.1.trans (ht.1.trans hw.1), hw.2⟩).2
                  _ ≤ 1 := by
                      simp [Measure.real]
                      exact (ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                        (by simp [hlaw_univ])
              nlinarith [hs.1]
            have hm_t := hm_le t ⟨ht.1, htb.le⟩
            linarith
      · rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsub : Set.Ioo θ1_0 z ⊆ Function.support B ∩ Set.Ioo θ1_0 D.hi := fun w hw => by
            have hwb : w ∈ Set.Ioo θ1_0 b := ⟨hw.1, hw.2.trans hb_oo.1⟩
            have hQwz := hQ_mono ⟨h10_icc.1.trans hw.1.le, hw.2.le.trans hz_icc.2⟩ hz_icc hw.2.le
            have hpos_B : 0 < B w := by simp only [B, if_pos hwb]; linarith
            exact ⟨ne_of_gt hpos_B, hw.1, (hw.2.trans hz_oo.2).trans_le ht_star_icc.2⟩
          exact (hpos_oo θ1_0 z h10_icc.1 hz_oo.1 hz_icc.2).trans_le (measure_mono hsub)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
          exact (hB_bd w ⟨h10_icc.1.trans hw.1.le, hw.2.le⟩).1
        · exact hB_int.integrableOn
    · -- Case 2: ∀ b ∈ (z, t_star), Q b = Q z
      push Not at hcase
      have hQ_const_z : ∀ b ∈ Set.Ico z t_star, Q b = Q z := by
        intro b hb
        rcases eq_or_lt_of_le hb.1 with rfl | hlt
        · rfl
        · have hb_icc : b ∈ Set.Icc D.lo D.hi := ⟨hz_icc.1.trans hlt.le, hb.2.le.trans ht_star_icc.2⟩
          exact le_antisymm (hcase b ⟨hlt, hb.2⟩) (hQ_mono hz_icc hb_icc hlt.le)
      let c := (z + t_star) / 2
      have hzc : z < c := by dsimp [c]; linarith [hz_oo.2]
      have hct : c < t_star := by dsimp [c]; linarith [hz_oo.2]
      have hc_icc : c ∈ Set.Icc D.lo D.hi := ⟨hz_icc.1.trans hzc.le, hct.le.trans ht_star_icc.2⟩
      have hQEc : Q z < QE D n k c := hz_lt.trans (hQE_strict hz_icc hc_icc hzc)
      obtain ⟨m, hm_pos, hm_le⟩ := hmin_gap c (hθ0_10.le.trans (hz_oo.1.le.trans hzc.le)) hct
      by_cases hstar_hi : t_star = D.hi
      · let B : ℝ → ℝ := fun t => if t ∈ Set.Ioc c D.hi then 1 - Q t else 0
        have hB_eq_ind : B = (Set.Ioc c D.hi).indicator (fun w => 1 - Q w) := by
          ext w; dsimp only [B]
          by_cases hw : w ∈ Set.Ioc c D.hi
          · rw [if_pos hw, Set.indicator_of_mem hw]
          · rw [if_neg hw, Set.indicator_of_notMem hw]
        have hB_aesm : AEStronglyMeasurable B D.law := by
          rw [hB_eq_ind]
          exact ((aesm_of_continuousOn_6 D (fun _ => 1) continuousOn_const).sub hQ_aesm).indicator
            measurableSet_Ioc
        have hB_bd : ∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ B t ∧ B t ≤ 1 := by
          intro t ht
          by_cases htc : t ∈ Set.Ioc c D.hi
          · simp only [B, if_pos htc]
            exact ⟨sub_nonneg.mpr (hQ_b t ht).2, by linarith [(hQ_b t ht).1]⟩
          · simp only [B, if_neg htc]; norm_num
        have hB_int : Integrable B D.law :=
          integrable_of_bound_ae_6 D B hB_aesm 1 zero_le_one fun w hw => by
            rw [abs_of_nonneg (hB_bd w hw).1]; exact (hB_bd w hw).2
        have hgap_pos : 0 < QE D n k c - Q z := sub_pos.mpr hQEc
        have h1Q_pos : 0 < 1 - Q z := by linarith [(hQE_b c hc_icc).2]
        let s0 := min (min 1 ((QE D n k c - Q z) / (1 - Q z))) m
        have hs0_pos : 0 < s0 := lt_min (lt_min zero_lt_one (div_pos hgap_pos h1Q_pos)) hm_pos
        refine ⟨B, s0, hs0_pos, (min_le_left _ _).trans (min_le_left _ _), hB_bd, ?_, ?_, hB_aesm, ?_⟩
        · intro t ht
          have hnot : t ∉ Set.Ioc c D.hi := fun h => by linarith [ht, hz_oo.1, hzc, h.1]
          simp only [B, if_neg hnot]
        · intro s hs
          have hs1 : s ≤ 1 := hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))
          have hsgap : s * (1 - Q z) ≤ QE D n k c - Q z := by
            have h1 : s ≤ (QE D n k c - Q z) / (1 - Q z) :=
              hs.2.trans ((min_le_left _ _).trans (min_le_right _ _))
            exact (le_div_iff₀ h1Q_pos).mp h1
          have hsm : s ≤ m := hs.2.trans (min_le_right _ _)
          refine ⟨fun t ht => ?_, fun x hx y hy hxy => ?_, fun t ht => ?_⟩
          · by_cases htc : t ∈ Set.Ioc c D.hi
            · simp only [B, if_pos htc]
              have : Q t + s * (1 - Q t) = (1 - s) * Q t + s * 1 := by ring
              rw [this]
              exact ⟨by nlinarith [hs.1, (hQ_b t ht).1], by nlinarith [hs.1, (hQ_b t ht).2]⟩
            · simp only [B, if_neg htc, mul_zero, add_zero]
              exact hQ_b t ht
          · by_cases hxc : x ∈ Set.Ioc c D.hi <;> by_cases hyc : y ∈ Set.Ioc c D.hi
            · simp only [B, if_pos hxc, if_pos hyc]
              have : Q x + s * (1 - Q x) ≤ Q y + s * (1 - Q y) ↔
                  (1 - s) * Q x ≤ (1 - s) * Q y := by constructor <;> intro h <;> linarith
              rw [this]
              exact mul_le_mul_of_nonneg_left (hQ_mono hx hy hxy) (sub_nonneg.mpr hs1)
            · exfalso; exact hyc ⟨hxc.1.trans_le hxy, hy.2⟩
            · simp only [B, if_neg hxc, if_pos hyc, mul_zero, add_zero]
              have hQxy := hQ_mono hx hy hxy
              have h1 := (hQ_b y hy).2
              nlinarith [hs.1]
            · simp only [B, if_neg hxc, if_neg hyc, mul_zero, add_zero]
              exact hQ_mono hx hy hxy
          · rcases le_or_gt c t with hct_le | htc_lt
            · have heq_set : Set.Ico t D.hi =ᵐ[D.law] Set.Icc t D.hi := by
                rw [ae_eq_set]
                constructor
                · have : Set.Ico t D.hi \ Set.Icc t D.hi = ∅ := by
                    ext w; simp only [Set.mem_sdiff, Set.mem_Ico, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
                    rintro ⟨⟨h1, h2⟩, h3⟩
                    exact h3 ⟨h1, h2.le⟩
                  rw [this, measure_empty]
                · have hsub_hi : Set.Icc t D.hi \ Set.Ico t D.hi ⊆ {D.hi} := by
                    intro w ⟨hw1, hw2⟩
                    simp only [Set.mem_Ico, not_and, not_lt] at hw2
                    have : w = D.hi := le_antisymm hw1.2 (hw2 hw1.1)
                    simp [this]
                  exact measure_mono_null hsub_hi (hcount {D.hi} (Set.countable_singleton D.hi))
              have hle_on : ∀ w ∈ Set.Ico t D.hi, Q w + s * B w ≤ QE D n k w := by
                intro w hw
                have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hθ0.1.trans (ht.1.trans hw.1), hw.2.le⟩
                have hQ_eq : Q w = Q z := hQ_const_z w ⟨hzc.le.trans (hct_le.trans hw.1), by rw [hstar_hi]; exact hw.2⟩
                have hcw : c ≤ w := hct_le.trans hw.1
                have hQE_cw : QE D n k c ≤ QE D n k w := (hQE_strict.monotoneOn) hc_icc hw_icc hcw
                by_cases hwc : c < w
                · have hw_ioc : w ∈ Set.Ioc c D.hi := ⟨hwc, hw.2.le⟩
                  simp only [B, if_pos hw_ioc, hQ_eq]
                  linarith
                · have hw_not : w ∉ Set.Ioc c D.hi := fun h => hwc h.1
                  simp only [B, if_neg hw_not, mul_zero, add_zero, hQ_eq]
                  exact hQEc.le.trans hQE_cw
              simp only [cumAlloc]
              rw [← setIntegral_congr_set heq_set]
              conv_rhs => rw [← setIntegral_congr_set heq_set]
              exact setIntegral_mono_on (show IntegrableOn (fun w => Q w + s * B w) (Set.Ico t D.hi) D.law from
                  (hQ_int.add (hB_int.const_mul s)).integrableOn)
                hQE_int.integrableOn measurableSet_Ico hle_on
            · have hdiff_le : cumAlloc D (fun w => Q w + s * B w) t - cumAlloc D Q t ≤ s := by
                have hsum : cumAlloc D (fun w => Q w + s * B w) t =
                    cumAlloc D Q t + s * ∫ w in Set.Icc t D.hi, B w ∂D.law := by
                  simp only [cumAlloc]
                  rw [integral_add hQ_int.integrableOn (hB_int.integrableOn.const_mul s),
                    integral_const_mul]
                rw [hsum, add_sub_cancel_left]
                have hI : ∫ w in Set.Icc t D.hi, B w ∂D.law ≤ 1 := by
                  calc ∫ w in Set.Icc t D.hi, B w ∂D.law
                      ≤ ∫ _ in Set.Icc t D.hi, (1 : ℝ) ∂D.law := by
                        refine setIntegral_mono_on hB_int.integrableOn (integrable_const 1 |>.integrableOn)
                          measurableSet_Icc fun w hw => ?_
                        exact (hB_bd w ⟨hθ0.1.trans (ht.1.trans hw.1), hw.2⟩).2
                    _ ≤ 1 := by
                        simp [Measure.real]
                        exact (ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                          (by simp [hlaw_univ])
                nlinarith [hs.1]
              have hm_t := hm_le t ⟨ht.1, htc_lt.le⟩
              linarith
        · rw [setIntegral_pos_iff_support_of_nonneg_ae]
          · have hsub : Set.Ioo c D.hi ⊆ Function.support B ∩ Set.Ioo θ1_0 D.hi := fun w hw => by
              have hwc : w ∈ Set.Ioc c D.hi := ⟨hw.1, hw.2.le⟩
              have hQ_eq : Q w = Q z := hQ_const_z w ⟨hzc.le.trans hw.1.le, by rw [hstar_hi]; exact hw.2⟩
              have hpos_B : 0 < B w := by simp only [B, if_pos hwc, hQ_eq]; exact h1Q_pos
              exact ⟨ne_of_gt hpos_B, hz_oo.1.trans (hzc.trans hw.1), hw.2⟩
            have hc_hi : c < D.hi := by linarith [hct, hstar_hi]
            exact (hpos_oo c D.hi hc_icc.1 hc_hi le_rfl).trans_le (measure_mono hsub)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
            exact (hB_bd w ⟨h10_icc.1.trans hw.1.le, hw.2.le⟩).1
          · exact hB_int.integrableOn
      · -- Case 2b: t_star < D.hi
        have hstar_lt_hi : t_star < D.hi := lt_of_le_of_ne ht_star_icc.2 hstar_hi
        have hQE_le_Q_above : ∀ w ∈ Set.Ioc t_star D.hi, QE D n k t_star ≤ Q w := by
          intro w hw
          have hw_ge_oo : ∀ y ∈ Set.Ioo t_star D.hi, QE D n k t_star ≤ Q y := by
            intro y hy
            by_contra hlt_Q; push Not at hlt_Q
            have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨ht_star_icc.1.trans hy.1.le, hy.2.le⟩
            have h_pos_diff : 0 < ∫ t in Set.Ioo t_star y, (QE D n k t - Q t) ∂D.law := by
              rw [setIntegral_pos_iff_support_of_nonneg_ae]
              · have hsub : Set.Ioo t_star y ⊆ Function.support (fun t => QE D n k t - Q t) ∩ Set.Ioo t_star y := by
                  intro t ht
                  have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨ht_star_icc.1.trans ht.1.le, ht.2.le.trans hy_icc.2⟩
                  have hQt : Q t ≤ Q y := hQ_mono ht_icc hy_icc ht.2.le
                  have hQEt : QE D n k t_star < QE D n k t := hQE_strict ht_star_icc ht_icc ht.1
                  exact ⟨ne_of_gt (by linarith), ht⟩
                exact (hpos_oo t_star y ht_star_icc.1 hy.1 hy.2.le).trans_le (measure_mono hsub)
              · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨ht_star_icc.1.trans ht.1.le, ht.2.le.trans hy_icc.2⟩
                have hQt : Q t ≤ Q y := hQ_mono ht_icc hy_icc ht.2.le
                have hQEt : QE D n k t_star < QE D n k t := hQE_strict ht_star_icc ht_icc ht.1
                exact sub_nonneg.mpr (by linarith only [hlt_Q, hQt, hQEt])
              · exact (hQE_int.sub hQ_int).integrableOn
            have hsub_eq : ∫ t in Set.Ioo t_star y, (QE D n k t - Q t) ∂D.law =
                cumAlloc D Q y - cumAlloc D (QE D n k) y := by
              rw [integral_sub hQE_int.integrableOn hQ_int.integrableOn,
                ← hcumQE_sub t_star ht_star_icc y hy_icc hy.1.le,
                ← hcumQ_sub t_star ht_star_icc y hy_icc hy.1.le]
              linarith [ht_star_mem.2]
            linarith [hCIF y hy_icc]
          by_cases hw_hi : w = D.hi
          · subst hw_hi
            let mid := (t_star + D.hi) / 2
            have hm_oo : mid ∈ Set.Ioo t_star D.hi := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
            have hm_icc : mid ∈ Set.Icc D.lo D.hi := ⟨ht_star_icc.1.trans hm_oo.1.le, hm_oo.2.le⟩
            exact (hw_ge_oo mid hm_oo).trans (hQ_mono hm_icc (Set.right_mem_Icc.mpr D.lo_lt_hi.le) hm_oo.2.le)
          · exact hw_ge_oo w ⟨hw.1, lt_of_le_of_ne hw.2 hw_hi⟩
        let B : ℝ → ℝ := fun w => if w ∈ Set.Ioc c t_star then max 0 (QE D n k t_star - Q w) else 0
        have hgap_pos : 0 < QE D n k c - Q z := sub_pos.mpr hQEc
        have hQE_star_pos : 0 < QE D n k t_star - Q z := by
          linarith [hQE_strict hc_icc ht_star_icc hct]
        let s0 := min (min 1 ((QE D n k c - Q z) / (QE D n k t_star - Q z))) m
        have hs0_pos : 0 < s0 := lt_min (lt_min zero_lt_one (div_pos hgap_pos hQE_star_pos)) hm_pos
        have hB_aesm : AEStronglyMeasurable B D.law := by
          have hae1 : AEStronglyMeasurable (fun w => QE D n k t_star - Q w) D.law :=
            (aesm_of_continuousOn_6 D (fun _ => QE D n k t_star) continuousOn_const).sub hQ_aesm
          have hae2 : AEStronglyMeasurable (fun w => max (0 : ℝ) (QE D n k t_star - Q w)) D.law :=
            aesm_of_continuousOn_6 D (fun _ => (0 : ℝ)) continuousOn_const |>.sup hae1
          have hB_eq_ind : B = (Set.Ioc c t_star).indicator (fun w => max 0 (QE D n k t_star - Q w)) := by
            ext w; simp only [B, Set.indicator_apply]
          rw [hB_eq_ind]
          exact hae2.indicator measurableSet_Ioc
        have hB_bd : ∀ w ∈ Set.Icc D.lo D.hi, 0 ≤ B w ∧ B w ≤ 1 := by
          intro w hw
          by_cases hwc : w ∈ Set.Ioc c t_star
          · simp only [B, if_pos hwc]
            exact ⟨le_max_left _ _, max_le zero_le_one (by linarith only [(hQE_b t_star ht_star_icc).2, (hQ_b w hw).1])⟩
          · simp only [B, if_neg hwc]; norm_num
        have hB_int : Integrable B D.law :=
          integrable_of_bound_ae_6 D B hB_aesm 1 zero_le_one fun w hw => by
            rw [abs_of_nonneg (hB_bd w hw).1]; exact (hB_bd w hw).2
        refine ⟨B, s0, hs0_pos, (min_le_left _ _).trans (min_le_left _ _), hB_bd, ?_, ?_, hB_aesm, ?_⟩
        · intro t ht
          have hnot : t ∉ Set.Ioc c t_star := fun h => by linarith only [ht, hz_oo.1, hzc, h.1]
          simp only [B, if_neg hnot]
        · intro s hs
          have hs1 : s ≤ 1 := hs.2.trans ((min_le_left _ _).trans (min_le_left _ _))
          have hsgap : s * (QE D n k t_star - Q z) ≤ QE D n k c - Q z := by
            have h1 : s ≤ (QE D n k c - Q z) / (QE D n k t_star - Q z) :=
              hs.2.trans ((min_le_left _ _).trans (min_le_right _ _))
            exact (le_div_iff₀ hQE_star_pos).mp h1
          have hsm : s ≤ m := hs.2.trans (min_le_right _ _)
          have hformula : ∀ w ∈ Set.Ioc c t_star,
              Q w + s * B w = (1 - s) * Q w + s * max (Q w) (QE D n k t_star) := by
            intro w hw
            simp only [B, if_pos hw]
            rcases le_total (Q w) (QE D n k t_star) with hle | hle
            · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_right hle]; ring
            · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_left hle]; ring
          refine ⟨fun t ht => ?_, fun x hx y hy hxy => ?_, fun t ht => ?_⟩
          · by_cases htc : t ∈ Set.Ioc c t_star
            · rw [hformula t htc]
              have hmax_b : 0 ≤ max (Q t) (QE D n k t_star) ∧ max (Q t) (QE D n k t_star) ≤ 1 :=
                ⟨le_trans (hQ_b t ht).1 (le_max_left _ _),
                  max_le (hQ_b t ht).2 (hQE_b t_star ht_star_icc).2⟩
              exact ⟨by nlinarith only [hs.1, hs1, hmax_b.1, hmax_b.2, (hQ_b t ht).1, (hQ_b t ht).2],
                by nlinarith only [hs.1, hs1, hmax_b.1, hmax_b.2, (hQ_b t ht).1, (hQ_b t ht).2]⟩
            · simp only [B, if_neg htc, mul_zero, add_zero]
              exact hQ_b t ht
          · dsimp only
            by_cases hxc : x ∈ Set.Ioc c t_star <;> by_cases hyc : y ∈ Set.Ioc c t_star
            · rw [hformula x hxc, hformula y hyc]
              have hQxy := hQ_mono hx hy hxy
              have hmax_xy : max (Q x) (QE D n k t_star) ≤ max (Q y) (QE D n k t_star) :=
                max_le_max hQxy le_rfl
              nlinarith only [hs.1, hs1, hQxy, hmax_xy]
            · rw [hformula x hxc]
              have hynot : y ∉ Set.Ioc c t_star := hyc
              simp only [B, if_neg hynot, mul_zero, add_zero]
              have hty : t_star < y := by
                by_contra hle; push Not at hle
                exact hynot ⟨hxc.1.trans_le hxy, hle⟩
              have hQxy := hQ_mono hx hy hxy
              have hQE_y := hQE_le_Q_above y ⟨hty, hy.2⟩
              have hmax_le : max (Q x) (QE D n k t_star) ≤ Q y := max_le hQxy hQE_y
              nlinarith only [hs.1, hs1, hQxy, hmax_le]
            · rw [hformula y hyc]
              simp only [B, if_neg hxc, mul_zero, add_zero]
              have hQxy := hQ_mono hx hy hxy
              have hQle : Q y ≤ max (Q y) (QE D n k t_star) := le_max_left _ _
              nlinarith only [hs.1, hs1, hQxy, hQle]
            · simp only [B, if_neg hxc, if_neg hyc, mul_zero, add_zero]
              exact hQ_mono hx hy hxy
          · rcases lt_or_ge t_star t with hstar_t | ht_star
            · have heq : cumAlloc D (fun w => Q w + s * B w) t = cumAlloc D Q t := by
                refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
                have hnot : w ∉ Set.Ioc c t_star := fun h => by linarith only [h.2, hstar_t, hw.1]
                simp only [B, if_neg hnot, mul_zero, add_zero]
              rw [heq]; exact hCIF t ⟨hθ0.1.trans ht.1, ht.2⟩
            · rcases le_or_gt c t with hct_le | htc_lt
              · have hunion : Set.Icc t D.hi = Set.Ico t t_star ∪ Set.Icc t_star D.hi := by
                  ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
                  constructor
                  · rintro ⟨h1, h2⟩
                    rcases lt_or_ge w t_star with hlt | hge
                    · exact Or.inl ⟨h1, hlt⟩
                    · exact Or.inr ⟨hge, h2⟩
                  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                    · exact ⟨h1, h2.le.trans ht_star_icc.2⟩
                    · exact ⟨ht_star.trans h1, h2⟩
                have hdisj : Disjoint (Set.Ico t t_star) (Set.Icc t_star D.hi) := by
                  rw [Set.disjoint_iff_forall_ne]
                  rintro a ha _ hb rfl
                  linarith only [ha.2, hb.1]
                have hQsB_int : Integrable (fun w => Q w + s * B w) D.law :=
                  hQ_int.add (hB_int.const_mul s)
                have hleft_le : ∫ w in Set.Ico t t_star, (Q w + s * B w) ∂D.law ≤
                    ∫ w in Set.Ico t t_star, QE D n k w ∂D.law := by
                  refine setIntegral_mono_on hQsB_int.integrableOn hQE_int.integrableOn
                    measurableSet_Ico fun w hw => ?_
                  have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hθ0.1.trans (ht.1.trans hw.1), hw.2.le.trans ht_star_icc.2⟩
                  have hQ_eq : Q w = Q z := hQ_const_z w ⟨hzc.le.trans (hct_le.trans hw.1), hw.2⟩
                  have hQE_cw : QE D n k c ≤ QE D n k w :=
                    (hQE_strict.monotoneOn) hc_icc hw_icc (hct_le.trans hw.1)
                  by_cases hwc : c < w
                  · have hw_ioc : w ∈ Set.Ioc c t_star := ⟨hwc, hw.2.le⟩
                    simp only [B, if_pos hw_ioc, hQ_eq, max_eq_right hQE_star_pos.le]
                    linarith only [hsgap, hQE_cw]
                  · have hw_not : w ∉ Set.Ioc c t_star := fun h => hwc h.1
                    simp only [B, if_neg hw_not, mul_zero, add_zero, hQ_eq]
                    exact hQEc.le.trans hQE_cw
                have hright_eq : ∫ w in Set.Icc t_star D.hi, (Q w + s * B w) ∂D.law =
                    ∫ w in Set.Icc t_star D.hi, QE D n k w ∂D.law := by
                  have hae : Set.Ioc t_star D.hi =ᵐ[D.law] Set.Icc t_star D.hi := by
                    rw [ae_eq_set]
                    constructor
                    · have : Set.Ioc t_star D.hi \ Set.Icc t_star D.hi = ∅ := by
                        ext w; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
                        rintro ⟨⟨h1, h2⟩, h3⟩; exact h3 ⟨h1.le, h2⟩
                      rw [this, measure_empty]
                    · have hsub_s : Set.Icc t_star D.hi \ Set.Ioc t_star D.hi ⊆ {t_star} := by
                        intro w ⟨hw1, hw2⟩
                        simp only [Set.mem_Ioc, not_and] at hw2
                        have : w = t_star := le_antisymm (not_lt.mp (fun h => hw2 h hw1.2)) hw1.1
                        simp [this]
                      exact measure_mono_null hsub_s (hcount {t_star} (Set.countable_singleton t_star))
                  have h1 : ∫ w in Set.Icc t_star D.hi, (Q w + s * B w) ∂D.law =
                      cumAlloc D Q t_star := by
                    rw [← setIntegral_congr_set hae]
                    have heq : ∫ w in Set.Ioc t_star D.hi, (Q w + s * B w) ∂D.law =
                        ∫ w in Set.Ioc t_star D.hi, Q w ∂D.law := by
                      refine setIntegral_congr_fun measurableSet_Ioc fun w hw => ?_
                      have hnot : w ∉ Set.Ioc c t_star := fun h => by linarith only [h.2, hw.1]
                      simp only [B, if_neg hnot, mul_zero, add_zero]
                    rw [heq, setIntegral_congr_set hae]
                    rfl
                  rw [h1, ht_star_mem.2]; rfl
                simp only [cumAlloc]
                rw [hunion, setIntegral_union hdisj measurableSet_Icc hQsB_int.integrableOn hQsB_int.integrableOn,
                  setIntegral_union hdisj measurableSet_Icc hQE_int.integrableOn hQE_int.integrableOn]
                linarith only [hleft_le, hright_eq]
              · have hdiff_le : cumAlloc D (fun w => Q w + s * B w) t - cumAlloc D Q t ≤ s := by
                  have hsum : cumAlloc D (fun w => Q w + s * B w) t =
                      cumAlloc D Q t + s * ∫ w in Set.Icc t D.hi, B w ∂D.law := by
                    simp only [cumAlloc]
                    rw [integral_add hQ_int.integrableOn (hB_int.integrableOn.const_mul s),
                      integral_const_mul]
                  rw [hsum, add_sub_cancel_left]
                  have hI : ∫ w in Set.Icc t D.hi, B w ∂D.law ≤ 1 := by
                    calc ∫ w in Set.Icc t D.hi, B w ∂D.law
                        ≤ ∫ _ in Set.Icc t D.hi, (1 : ℝ) ∂D.law := by
                          refine setIntegral_mono_on hB_int.integrableOn (integrable_const 1 |>.integrableOn)
                            measurableSet_Icc fun w hw => ?_
                          exact (hB_bd w ⟨hθ0.1.trans (ht.1.trans hw.1), hw.2⟩).2
                      _ ≤ 1 := by
                          simp [Measure.real]
                          exact (ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                            (by simp [hlaw_univ])
                  nlinarith only [hs.1, hI]
                have hm_t := hm_le t ⟨ht.1, htc_lt.le⟩
                linarith only [hdiff_le, hm_t, hsm]
        · rw [setIntegral_pos_iff_support_of_nonneg_ae]
          · have hsub : Set.Ioo c t_star ⊆ Function.support B ∩ Set.Ioo θ1_0 D.hi := fun w hw => by
              have hwc : w ∈ Set.Ioc c t_star := ⟨hw.1, hw.2.le⟩
              have hQ_eq : Q w = Q z := hQ_const_z w ⟨hzc.le.trans hw.1.le, hw.2⟩
              have hpos_B : 0 < B w := by
                simp only [B, if_pos hwc, hQ_eq, max_eq_right hQE_star_pos.le]
                exact hQE_star_pos
              exact ⟨ne_of_gt hpos_B, hz_oo.1.trans (hzc.trans hw.1), hw.2.trans hstar_lt_hi⟩
            exact (hpos_oo c t_star hc_icc.1 hct ht_star_icc.2).trans_le (measure_mono hsub)
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
            exact (hB_bd w ⟨h10_icc.1.trans hw.1.le, hw.2.le⟩).1
          · exact hB_int.integrableOn
  -- Combine hbump with left-side tie analysis
  obtain ⟨B, s0, hs0_pos, hs0_le1, hB_bd, hB_zero, hB_props, hB_aesm, hB_pos⟩ := hbump
  set C0_raw := ∫ t in Set.Ioo θ1_0 D.hi, B t ∂D.law
  have hC0_raw_pos : 0 < C0_raw := hB_pos
  have hC0_raw_eq : C0_raw = ∫ t in Set.Icc θ1_0 D.hi, B t ∂D.law := by
    have hae : Set.Ioo θ1_0 D.hi =ᵐ[D.law] Set.Icc θ1_0 D.hi := by
      rw [ae_eq_set]
      constructor
      · have : Set.Ioo θ1_0 D.hi \ Set.Icc θ1_0 D.hi = ∅ := by
          ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, h3⟩; exact h3 ⟨h1.le, h2.le⟩
        rw [this, measure_empty]
      · have hsub : Set.Icc θ1_0 D.hi \ Set.Ioo θ1_0 D.hi ⊆ {θ1_0, D.hi} := by
          intro x ⟨hx1, hx2⟩
          simp only [Set.mem_Ioo, not_and] at hx2
          by_cases hx10 : x = θ1_0
          · simp [hx10]
          · have : x = D.hi := le_antisymm hx1.2 (not_lt.mp (fun h => hx2 (lt_of_le_of_ne hx1.1 (Ne.symm hx10)) h))
            simp [this]
        have hcnt : ({θ1_0, D.hi} : Set ℝ).Countable := (Set.countable_singleton D.hi).insert θ1_0
        exact measure_mono_null hsub (hcount _ hcnt)
    rw [← setIntegral_congr_set hae]
  have hB_int : Integrable B D.law :=
    integrable_of_bound_ae_6 D B hB_aesm 1 zero_le_one fun w hw => by
      rw [abs_of_nonneg (hB_bd w hw).1]; exact (hB_bd w hw).2
  let S_tie_left : Set ℝ := { t ∈ Set.Icc D.lo θ0 | cumAlloc D Q t = cumAlloc D (QE D n k) t }
  by_cases hleft_empty : ¬ S_tie_left.Nonempty
  · exact partA_caseA_6 D n k η α hk hkn hη hα Q U hopt
      hU_cont hU_lo_nn hQ_aesm hQ_int hcumQ_cont hcumQE_cont
      θ0 hθ0 θ1_0 hθ0_10 h10_icc B s0 hs0_pos hB_bd hB_props hB_aesm hB_pos hB_int
      hleft_empty
  · push Not at hleft_empty
    exact partA_caseB_6 D n k η α hk hkn hη hα Q U hopt
      hU_cont hU_lo_nn hQ_aesm hQ_int hQE_int
      hcumQ_sub hcumQ_cont hcumQE_sub hcumQE_cont
      θ0 hθ0 hslack ε0 hε0_pos rfl b1 θ1_0 hθ0_10 h10_b1 hU_le_ε0 h10_hi h10_icc
      B s0 hs0_pos hs0_le1 hB_bd hB_zero hB_props hB_aesm hB_pos hC0_raw_eq hB_int
      hleft_empty

private noncomputable def pieceW_6 (u0 u1 η s t : ℝ) : ℝ :=
  max u0 (min u1 (u0 + η * (t - s)))

private noncomputable def patchIcc_6 (θ b : ℝ) (g f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Icc θ b then g t else f t

private lemma solution_U_eq_W_6
    (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ)
    (hη : 0 < η) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U)
    (hQ_aesm : AEStronglyMeasurable Q D.law) (hQ_int : Integrable Q D.law)
    (hU_cont : ContinuousOn U (Set.Icc D.lo D.hi)) (hU_lo_nn : 0 ≤ U D.lo)
    (hU_bd : ∀ t ∈ Set.Icc D.lo D.hi, |U t| ≤ 1) (hU_int : Integrable U D.law)
    (θ b b0 m_gap s_star : ℝ)
    (hθ : θ ∈ Set.Icc D.lo D.hi) (hθb : θ < b) (hb_icc : b ∈ Set.Icc D.lo D.hi) (hbb0 : b ≤ b0)
    (hUQ_on : ∀ t ∈ Set.Icc θ b, U t = Q t)
    (hm_pos : 0 < m_gap) (hm_le : ∀ t ∈ Set.Icc θ b0, m_gap ≤ cumAlloc D (QE D n k) t - cumAlloc D Q t)
    (hUb_gap : U b - U θ ≤ m_gap)
    (hWs : pieceW_6 (U θ) (U b) η s_star θ = U θ ∧ pieceW_6 (U θ) (U b) η s_star b = U b ∧
      (∀ t ∈ Set.Icc θ b, U θ ≤ pieceW_6 (U θ) (U b) η s_star t ∧ pieceW_6 (U θ) (U b) η s_star t ≤ U b) ∧
      (∀ x ∈ Set.Icc θ b, ∀ y ∈ Set.Icc θ b, x ≤ y →
        0 ≤ pieceW_6 (U θ) (U b) η s_star y - pieceW_6 (U θ) (U b) η s_star x ∧
        pieceW_6 (U θ) (U b) η s_star y - pieceW_6 (U θ) (U b) η s_star x ≤ η * (y - x)) ∧
      ContinuousOn (pieceW_6 (U θ) (U b) η s_star) (Set.Icc θ b))
    (hW_int_s : IntegrableOn (pieceW_6 (U θ) (U b) η s_star) (Set.Icc θ b) D.law)
    (hs_star_eq : ∫ t in Set.Icc θ b, pieceW_6 (U θ) (U b) η s_star t ∂D.law = ∫ t in Set.Icc θ b, U t ∂D.law)
    (hθQ_int : Integrable (fun t => α * t * Q t) D.law) :
    ∀ t ∈ Set.Icc θ b, U t = pieceW_6 (U θ) (U b) η s_star t := by
  rcases hopt.1 with ⟨hQ_b, hQ_mono, hCIF, hIC⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, hIC3⟩
  rcases law_props_6 D with ⟨hlaw_univ, hcompl, _, hpos_oo⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  let L := (U b - U θ) / η
  let W_star := pieceW_6 (U θ) (U b) η s_star
  by_contra hne_all
  push Not at hne_all
  obtain ⟨t0, ht0_mem, ht0_ne⟩ := hne_all
  let Q_new : ℝ → ℝ := patchIcc_6 θ b W_star Q
  let U_new : ℝ → ℝ := patchIcc_6 θ b W_star U
  have hQ_new_b : ∀ t ∈ Set.Icc D.lo D.hi, 0 ≤ Q_new t ∧ Q_new t ≤ 1 := fun t ht => by
    by_cases htb : t ∈ Set.Icc θ b
    · simp only [Q_new, patchIcc_6, if_pos htb]
      have h1 := hWs.2.2.1 t htb
      have hUθ_nn : 0 ≤ U θ := le_trans hU_lo_nn (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ hθ hθ.1).1)
      have hUb_le : U b ≤ 1 := (hU_le_Q b hb_icc).trans (hQ_b b hb_icc).2
      exact ⟨by linarith only [h1.1, hUθ_nn], by linarith only [h1.2, hUb_le]⟩
    · simp only [Q_new, patchIcc_6, if_neg htb]; exact hQ_b t ht
  have hQ_new_mono : MonotoneOn Q_new (Set.Icc D.lo D.hi) := by
    intro x hx y hy hxy
    by_cases hxb : x ∈ Set.Icc θ b <;> by_cases hyb : y ∈ Set.Icc θ b
    · simp only [Q_new, patchIcc_6, if_pos hxb, if_pos hyb]
      exact sub_nonneg.mp (hWs.2.2.2.1 x hxb y hyb hxy).1
    · simp only [Q_new, patchIcc_6, if_pos hxb, if_neg hyb]
      have hby : b ≤ y := by
        by_contra hlt; push Not at hlt
        exact hyb ⟨hxb.1.trans hxy, hlt.le⟩
      have h1 := (hWs.2.2.1 x hxb).2
      have h2 : U b = Q b := hUQ_on b ⟨hθb.le, le_rfl⟩
      have h3 : Q b ≤ Q y := hQ_mono hb_icc hy hby
      linarith only [h1, h2, h3]
    · simp only [Q_new, patchIcc_6, if_neg hxb, if_pos hyb]
      have hxθ : x ≤ θ := by
        by_contra hlt; push Not at hlt
        exact hxb ⟨hlt.le, hxy.trans hyb.2⟩
      have h1 : Q x ≤ Q θ := hQ_mono hx hθ hxθ
      have h2 : U θ = Q θ := hUQ_on θ ⟨le_rfl, hθb.le⟩
      have h3 := (hWs.2.2.1 y hyb).1
      linarith only [h1, h2, h3]
    · simp only [Q_new, patchIcc_6, if_neg hxb, if_neg hyb]; exact hQ_mono hx hy hxy
  have hU_new_lip : ∀ x ∈ Set.Icc D.lo D.hi, ∀ y ∈ Set.Icc D.lo D.hi, x ≤ y →
      0 ≤ U_new y - U_new x ∧ U_new y - U_new x ≤ η * (y - x) := by
    intro x hx y hy hxy
    by_cases hxb : x ∈ Set.Icc θ b <;> by_cases hyb : y ∈ Set.Icc θ b
    · simp only [U_new, patchIcc_6, if_pos hxb, if_pos hyb]
      exact hWs.2.2.2.1 x hxb y hyb hxy
    · simp only [U_new, patchIcc_6, if_pos hxb, if_neg hyb]
      have hby : b ≤ y := by
        by_contra hlt; push Not at hlt
        exact hyb ⟨hxb.1.trans hxy, hlt.le⟩
      have hxb_lip := hWs.2.2.2.1 x hxb b ⟨hθb.le, le_rfl⟩ hxb.2
      have hby_lip := hU_lip b hb_icc y hy hby
      rw [hWs.2.1] at hxb_lip
      exact ⟨by linarith only [hxb_lip.1, hby_lip.1], by linarith only [hxb_lip.2, hby_lip.2]⟩
    · simp only [U_new, patchIcc_6, if_neg hxb, if_pos hyb]
      have hxθ : x ≤ θ := by
        by_contra hlt; push Not at hlt
        exact hxb ⟨hlt.le, hxy.trans hyb.2⟩
      have hxθ_lip := hU_lip x hx θ hθ hxθ
      have hθy_lip := hWs.2.2.2.1 θ ⟨le_rfl, hθb.le⟩ y hyb hyb.1
      rw [hWs.1] at hθy_lip
      exact ⟨by linarith only [hxθ_lip.1, hθy_lip.1], by linarith only [hxθ_lip.2, hθy_lip.2]⟩
    · simp only [U_new, patchIcc_6, if_neg hxb, if_neg hyb]
      by_cases hxy_split : x < θ ∧ b < y
      · have hxθ_lip := hU_lip x hx θ hθ hxy_split.1.le
        have hθb_lip := hU_lip θ hθ b hb_icc hθb.le
        have hby_lip := hU_lip b hb_icc y hy hxy_split.2.le
        exact ⟨by linarith only [hxθ_lip.1, hθb_lip.1, hby_lip.1],
          by linarith only [hxθ_lip.2, hθb_lip.2, hby_lip.2]⟩
      · exact hU_lip x hx y hy hxy
  have hU_new_le_Q : ∀ t ∈ Set.Icc D.lo D.hi, U_new t ≤ Q_new t := fun t ht => by
    by_cases htb : t ∈ Set.Icc θ b
    · simp only [U_new, Q_new, patchIcc_6, if_pos htb, le_rfl]
    · simp only [U_new, Q_new, patchIcc_6, if_neg htb]; exact hU_le_Q t ht
  have hU_new_deriv : ∀ t ∈ Set.Ico D.lo D.hi, U_new t < Q_new t →
      HasDerivWithinAt U_new η (Set.Ici t) t := by
    intro t ht hlt
    have ht_not : t ∉ Set.Icc θ b := fun h => by
      simp only [U_new, Q_new, patchIcc_6, if_pos h] at hlt
      exact lt_irrefl _ hlt
    have hUQ_t : U t < Q t := by simpa only [U_new, Q_new, patchIcc_6, if_neg ht_not] using hlt
    have hderiv_U := hIC3 t ht hUQ_t
    rcases lt_or_gt_of_ne (show t ≠ θ from fun h => ht_not ⟨h.symm.le, h ▸ hθb.le⟩) with htθ | hθt
    · have hev : U_new =ᶠ[nhdsWithin t (Set.Ici t)] U := by
        rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
        refine ⟨θ - t, sub_pos.mpr htθ, fun x hx => ?_⟩
        have hx_ball : |x - t| < θ - t := by simpa [Real.dist_eq] using hx.1
        have hx_lt : x < θ := by linarith [(abs_lt.mp hx_ball).2]
        have hnot : x ∉ Set.Icc θ b := fun h => not_le.mpr hx_lt h.1
        change U_new x = U x
        simp only [U_new, patchIcc_6, if_neg hnot]
      exact hderiv_U.congr_of_eventuallyEq hev (by simp only [U_new, patchIcc_6, if_neg ht_not])
    · have hbt : b < t := by
        by_contra hle; push Not at hle
        exact ht_not ⟨hθt.le, hle⟩
      have hev : U_new =ᶠ[nhdsWithin t (Set.Ici t)] U := by
        rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
        refine ⟨t - b, sub_pos.mpr hbt, fun x hx => ?_⟩
        have htx : t ≤ x := hx.2
        have hnot : x ∉ Set.Icc θ b := fun h => by linarith [h.2]
        change U_new x = U x
        simp only [U_new, patchIcc_6, if_neg hnot]
      exact hderiv_U.congr_of_eventuallyEq hev (by simp only [U_new, patchIcc_6, if_neg ht_not])
  have hQ_new_aesm : AEStronglyMeasurable Q_new D.law := aesm_of_monotoneOn_6 D Q_new hQ_new_mono
  have hQ_new_int : Integrable Q_new D.law :=
    integrable_of_bound_ae_6 D Q_new hQ_new_aesm 1 zero_le_one fun t ht => by
      rw [abs_of_nonneg (hQ_new_b t ht).1]; exact (hQ_new_b t ht).2
  have hQ_new_CIF : CIF D n k Q_new := by
    intro t ht
    rcases lt_or_ge b t with hbt | htb
    · have heq : cumAlloc D Q_new t = cumAlloc D Q t := by
        refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
        have hnot : w ∉ Set.Icc θ b := fun h => by linarith only [h.2, hbt, hw.1]
        simp only [Q_new, patchIcc_6, if_neg hnot]
      rw [heq]; exact hCIF t ht
    · rcases lt_or_ge t θ with htθ | hθt
      · have hun : Set.Icc t D.hi = Set.Ico t θ ∪ (Set.Icc θ b ∪ Set.Ioc b D.hi) := by
          ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩
            rcases lt_or_ge w θ with hlt1 | hge1
            · exact Or.inl ⟨h1, hlt1⟩
            · rcases le_or_gt w b with hle2 | hgt2
              · exact Or.inr (Or.inl ⟨hge1, hle2⟩)
              · exact Or.inr (Or.inr ⟨hgt2, h2⟩)
          · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩))
            · exact ⟨h1, h2.le.trans hθ.2⟩
            · exact ⟨htθ.le.trans h1, h2.trans hb_icc.2⟩
            · exact ⟨(htθ.trans hθb).le.trans h1.le, h2⟩
        have hdisj1 : Disjoint (Set.Ico t θ) (Set.Icc θ b ∪ Set.Ioc b D.hi) := by
          rw [Set.disjoint_iff_forall_ne]
          rintro x hx _ (hy | hy) rfl
          · linarith only [hx.2, hy.1]
          · linarith only [hx.2, hθb, hy.1]
        have hdisj2 : Disjoint (Set.Icc θ b) (Set.Ioc b D.hi) := by
          rw [Set.disjoint_iff_forall_ne]; rintro x hx _ hy rfl; linarith only [hx.2, hy.1]
        have heq_Q : cumAlloc D Q_new t = cumAlloc D Q t := by
          simp only [cumAlloc]
          rw [hun, setIntegral_union hdisj1 (measurableSet_Icc.union measurableSet_Ioc)
              hQ_new_int.integrableOn hQ_new_int.integrableOn,
            setIntegral_union hdisj2 measurableSet_Ioc
              hQ_new_int.integrableOn hQ_new_int.integrableOn,
            setIntegral_union hdisj1 (measurableSet_Icc.union measurableSet_Ioc)
              hQ_int.integrableOn hQ_int.integrableOn,
            setIntegral_union hdisj2 measurableSet_Ioc
              hQ_int.integrableOn hQ_int.integrableOn]
          have hleft : ∫ w in Set.Ico t θ, Q_new w ∂D.law = ∫ w in Set.Ico t θ, Q w ∂D.law :=
            setIntegral_congr_fun measurableSet_Ico fun w hw => by
              have hnot : w ∉ Set.Icc θ b := fun h => not_lt.mpr h.1 hw.2
              simp only [Q_new, patchIcc_6, if_neg hnot]
          have hright : ∫ w in Set.Ioc b D.hi, Q_new w ∂D.law = ∫ w in Set.Ioc b D.hi, Q w ∂D.law :=
            setIntegral_congr_fun measurableSet_Ioc fun w hw => by
              have hnot : w ∉ Set.Icc θ b := fun h => not_le.mpr hw.1 h.2
              simp only [Q_new, patchIcc_6, if_neg hnot]
          have hmid : ∫ w in Set.Icc θ b, Q_new w ∂D.law = ∫ w in Set.Icc θ b, Q w ∂D.law := by
            have h1 : ∫ w in Set.Icc θ b, Q_new w ∂D.law = ∫ w in Set.Icc θ b, W_star w ∂D.law :=
              setIntegral_congr_fun measurableSet_Icc fun w hw => by simp only [Q_new, patchIcc_6, if_pos hw, W_star]
            have h2 : ∫ w in Set.Icc θ b, Q w ∂D.law = ∫ w in Set.Icc θ b, U w ∂D.law :=
              setIntegral_congr_fun measurableSet_Icc fun w hw => (hUQ_on w hw).symm
            linarith only [h1, h2, hs_star_eq]
          linarith only [hleft, hright, hmid]
        rw [heq_Q]; exact hCIF t ht
      · have hdiff_le : cumAlloc D Q_new t - cumAlloc D Q t ≤ m_gap := by
          have hsub : cumAlloc D Q_new t - cumAlloc D Q t =
              ∫ w in Set.Icc t D.hi, (Q_new w - Q w) ∂D.law := by
            simp only [cumAlloc]
            exact (integral_sub hQ_new_int.integrableOn hQ_int.integrableOn).symm
          rw [hsub]
          calc ∫ w in Set.Icc t D.hi, (Q_new w - Q w) ∂D.law
              ≤ ∫ _ in Set.Icc t D.hi, m_gap ∂D.law := by
                refine setIntegral_mono_on (hQ_new_int.sub hQ_int).integrableOn
                  (integrable_const m_gap |>.integrableOn) measurableSet_Icc fun w hw => ?_
                by_cases hwb : w ∈ Set.Icc θ b
                · simp only [Q_new, patchIcc_6, if_pos hwb]
                  have hQw : Q w = U w := (hUQ_on w hwb).symm
                  have hW_ub := (hWs.2.2.1 w hwb).2
                  have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hwb.1, hwb.2.trans hb_icc.2⟩
                  have hUθw := sub_nonneg.mp (hU_lip θ hθ w hw_icc hwb.1).1
                  rw [hQw]
                  linarith only [hW_ub, hUθw, hUb_gap]
                · simp only [Q_new, patchIcc_6, if_neg hwb, sub_self]; exact hm_pos.le
            _ ≤ m_gap := by
                simp [Measure.real]
                exact mul_le_of_le_one_left hm_pos.le
                  ((ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                    (by simp [hlaw_univ]))
        have hm_t := hm_le t ⟨hθt, htb.trans hbb0⟩
        linarith only [hdiff_le, hm_t]
  have hIC_new : ICcond D η Q_new U_new := ⟨hU_new_lip, hU_new_le_Q, hU_new_deriv⟩
  have hadm_new : Admissible D η n k Q_new U_new := ⟨hQ_new_b, hQ_new_mono, hQ_new_CIF, hIC_new⟩
  have hU_new_cont : ContinuousOn U_new (Set.Icc D.lo D.hi) :=
    continuousOn_of_ICcond_6 D η hη Q_new U_new hIC_new
  have hU_new_aesm : AEStronglyMeasurable U_new D.law := aesm_of_continuousOn_6 D U_new hU_new_cont
  have hU_new_bd : ∀ t ∈ Set.Icc D.lo D.hi, |U_new t| ≤ 1 := fun t ht => by
    have h1 : 0 ≤ U_new t := by
      have h0 : 0 ≤ U D.lo := hU_lo_nn
      have hlip := (hU_new_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) t ht ht.1).1
      have hlo_not : D.lo ∉ Set.Icc θ b ∨ θ = D.lo := by
        by_cases heq : θ = D.lo; exact Or.inr heq; exact Or.inl fun h => heq (le_antisymm h.1 hθ.1)
      rcases hlo_not with hnot | rfl
      · have : U_new D.lo = U D.lo := by simp only [U_new, patchIcc_6, if_neg hnot]
        linarith only [h0, hlip, this]
      · have hmem : D.lo ∈ Set.Icc D.lo b := ⟨le_rfl, hθb.le⟩
        have : U_new D.lo = U D.lo := by simp only [U_new, patchIcc_6, if_pos hmem]; exact hWs.1
        linarith only [h0, hlip, this]
    rw [abs_of_nonneg h1]; exact (hU_new_le_Q t ht).trans (hQ_new_b t ht).2
  have hU_new_int : Integrable U_new D.law := integrable_of_bound_ae_6 D U_new hU_new_aesm 1 zero_le_one hU_new_bd
  have hθQ_new_int : Integrable (fun t => α * t * Q_new t) D.law := by
    have ha : AEStronglyMeasurable (fun t => α * t * Q_new t) D.law :=
      ((continuous_const.mul continuous_id).aestronglyMeasurable).mul hQ_new_aesm
    refine integrable_of_bound_ae_6 D _ ha (|α| * max |D.lo| |D.hi|) (by positivity) fun t ht => ?_
    rw [abs_mul, abs_mul]
    have hθ_bd : |t| ≤ max |D.lo| |D.hi| := by
      rw [abs_le]
      exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, ht.1],
        ht.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
    have hQb : |Q_new t| ≤ 1 := by rw [abs_of_nonneg (hQ_new_b t ht).1]; exact (hQ_new_b t ht).2
    calc |α| * |t| * |Q_new t| ≤ |α| * max |D.lo| |D.hi| * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hθ_bd (abs_nonneg _)) hQb (abs_nonneg _) (by positivity)
      _ = |α| * max |D.lo| |D.hi| := mul_one _
  have hobj_sub : obj D α Q_new U_new - obj D α Q U =
      α * ∫ t in Set.Icc θ b, t * (W_star t - U t) ∂D.law := by
    have hU_diff0 : ∫ t, (U_new t - U t) ∂D.law = 0 := by
      have hae_icc : ∫ t, (U_new t - U t) ∂D.law = ∫ t in Set.Icc D.lo D.hi, (U_new t - U t) ∂D.law := by
        rw [← setIntegral_univ]
        refine (setIntegral_congr_set ?_).symm
        rw [ae_eq_set]
        refine ⟨by rw [Set.sdiff_univ, measure_empty], ?_⟩
        have hcomp : Set.univ \ Set.Icc D.lo D.hi = (Set.Icc D.lo D.hi)ᶜ := by ext; simp
        rw [hcomp]; exact hcompl
      have hun : Set.Icc D.lo D.hi = Set.Ico D.lo θ ∪ (Set.Icc θ b ∪ Set.Ioc b D.hi) := by
        ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_or_ge w θ with hlt1 | hge1
          · exact Or.inl ⟨h1, hlt1⟩
          · rcases le_or_gt w b with hle2 | hgt2
            · exact Or.inr (Or.inl ⟨hge1, hle2⟩)
            · exact Or.inr (Or.inr ⟨hgt2, h2⟩)
        · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩))
          · exact ⟨h1, h2.le.trans hθ.2⟩
          · exact ⟨hθ.1.trans h1, h2.trans hb_icc.2⟩
          · exact ⟨(hθ.1.trans hθb.le).trans h1.le, h2⟩
      have hdisj1 : Disjoint (Set.Ico D.lo θ) (Set.Icc θ b ∪ Set.Ioc b D.hi) := by
        rw [Set.disjoint_iff_forall_ne]
        rintro x hx _ (hy | hy) rfl
        · linarith only [hx.2, hy.1]
        · linarith only [hx.2, hθb, hy.1]
      have hdisj2 : Disjoint (Set.Icc θ b) (Set.Ioc b D.hi) := by
        rw [Set.disjoint_iff_forall_ne]; rintro x hx _ hy rfl; linarith only [hx.2, hy.1]
      have hUd : Integrable (fun t => U_new t - U t) D.law := hU_new_int.sub hU_int
      rw [hae_icc, hun,
        setIntegral_union hdisj1 (measurableSet_Icc.union measurableSet_Ioc) hUd.integrableOn hUd.integrableOn,
        setIntegral_union hdisj2 measurableSet_Ioc hUd.integrableOn hUd.integrableOn]
      have h1 : ∫ t in Set.Ico D.lo θ, (U_new t - U t) ∂D.law = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
          have hnot : t ∉ Set.Icc θ b := fun h => not_le.mpr ht.2 h.1
          simp only [U_new, patchIcc_6, if_neg hnot, sub_self]
      have h3 : ∫ t in Set.Ioc b D.hi, (U_new t - U t) ∂D.law = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
          have hnot : t ∉ Set.Icc θ b := fun h => not_le.mpr ht.1 h.2
          simp only [U_new, patchIcc_6, if_neg hnot, sub_self]
      have h2 : ∫ t in Set.Icc θ b, (U_new t - U t) ∂D.law = 0 := by
        have heq : ∫ t in Set.Icc θ b, (U_new t - U t) ∂D.law =
            ∫ t in Set.Icc θ b, (W_star t - U t) ∂D.law :=
          setIntegral_congr_fun measurableSet_Icc fun t ht => by simp only [U_new, patchIcc_6, if_pos ht, W_star]
        rw [heq, integral_sub hW_int_s hU_int.integrableOn]
        exact sub_eq_zero.mpr hs_star_eq
      linarith only [h1, h2, h3]
    have htQd_int : Integrable (fun t => t * (Q_new t - Q t)) D.law := by
      have ha : AEStronglyMeasurable (fun t => t * (Q_new t - Q t)) D.law :=
        continuous_id.aestronglyMeasurable.mul (hQ_new_aesm.sub hQ_aesm)
      refine integrable_of_bound_ae_6 D _ ha (2 * max |D.lo| |D.hi|) (by positivity) fun t ht => ?_
      rw [abs_mul]
      have hθ_bd : |t| ≤ max |D.lo| |D.hi| := by
        rw [abs_le]
        exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, ht.1],
          ht.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
      have h2 : |Q_new t - Q t| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith only [(hQ_new_b t ht).1, (hQ_b t ht).2], by linarith only [(hQ_new_b t ht).2, (hQ_b t ht).1]⟩
      calc |t| * |Q_new t - Q t| ≤ max |D.lo| |D.hi| * 2 := mul_le_mul hθ_bd h2 (abs_nonneg _) (by positivity)
        _ = 2 * max |D.lo| |D.hi| := mul_comm _ _
    have hQ_diff_eq : ∫ t, t * (Q_new t - Q t) ∂D.law =
        ∫ t in Set.Icc θ b, t * (W_star t - U t) ∂D.law := by
      have hae_icc : ∫ t, t * (Q_new t - Q t) ∂D.law = ∫ t in Set.Icc D.lo D.hi, t * (Q_new t - Q t) ∂D.law := by
        rw [← setIntegral_univ]
        refine (setIntegral_congr_set ?_).symm
        rw [ae_eq_set]
        refine ⟨by rw [Set.sdiff_univ, measure_empty], ?_⟩
        have hcomp : Set.univ \ Set.Icc D.lo D.hi = (Set.Icc D.lo D.hi)ᶜ := by ext; simp
        rw [hcomp]; exact hcompl
      have hun : Set.Icc D.lo D.hi = Set.Ico D.lo θ ∪ (Set.Icc θ b ∪ Set.Ioc b D.hi) := by
        ext w; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩
          rcases lt_or_ge w θ with hlt1 | hge1
          · exact Or.inl ⟨h1, hlt1⟩
          · rcases le_or_gt w b with hle2 | hgt2
            · exact Or.inr (Or.inl ⟨hge1, hle2⟩)
            · exact Or.inr (Or.inr ⟨hgt2, h2⟩)
        · rintro (⟨h1, h2⟩ | (⟨h1, h2⟩ | ⟨h1, h2⟩))
          · exact ⟨h1, h2.le.trans hθ.2⟩
          · exact ⟨hθ.1.trans h1, h2.trans hb_icc.2⟩
          · exact ⟨(hθ.1.trans hθb.le).trans h1.le, h2⟩
      have hdisj1 : Disjoint (Set.Ico D.lo θ) (Set.Icc θ b ∪ Set.Ioc b D.hi) := by
        rw [Set.disjoint_iff_forall_ne]
        rintro x hx _ (hy | hy) rfl
        · linarith only [hx.2, hy.1]
        · linarith only [hx.2, hθb, hy.1]
      have hdisj2 : Disjoint (Set.Icc θ b) (Set.Ioc b D.hi) := by
        rw [Set.disjoint_iff_forall_ne]; rintro x hx _ hy rfl; linarith only [hx.2, hy.1]
      rw [hae_icc, hun,
        setIntegral_union hdisj1 (measurableSet_Icc.union measurableSet_Ioc)
          htQd_int.integrableOn htQd_int.integrableOn,
        setIntegral_union hdisj2 measurableSet_Ioc htQd_int.integrableOn htQd_int.integrableOn]
      have h1 : ∫ t in Set.Ico D.lo θ, t * (Q_new t - Q t) ∂D.law = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
          have hnot : t ∉ Set.Icc θ b := fun h => not_le.mpr ht.2 h.1
          simp only [Q_new, patchIcc_6, if_neg hnot, sub_self, mul_zero]
      have h3 : ∫ t in Set.Ioc b D.hi, t * (Q_new t - Q t) ∂D.law = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
          have hnot : t ∉ Set.Icc θ b := fun h => not_le.mpr ht.1 h.2
          simp only [Q_new, patchIcc_6, if_neg hnot, sub_self, mul_zero]
      have h2 : ∫ t in Set.Icc θ b, t * (Q_new t - Q t) ∂D.law =
          ∫ t in Set.Icc θ b, t * (W_star t - U t) ∂D.law :=
        setIntegral_congr_fun measurableSet_Icc fun t ht => by
          simp only [Q_new, patchIcc_6, if_pos ht, hUQ_on t ht, W_star]
      linarith only [h1, h2, h3]
    calc obj D α Q_new U_new - obj D α Q U
        = ∫ t, ((α * t * Q_new t + (1 - α) * U_new t) - (α * t * Q t + (1 - α) * U t)) ∂D.law :=
          (integral_sub (hθQ_new_int.add (hU_new_int.const_mul (1 - α)))
            (hθQ_int.add (hU_int.const_mul (1 - α)))).symm
      _ = ∫ t, (α * (t * (Q_new t - Q t)) + (1 - α) * (U_new t - U t)) ∂D.law := by
          refine integral_congr_ae (ae_of_all _ fun t => by ring)
      _ = ∫ t, α * (t * (Q_new t - Q t)) ∂D.law + ∫ t, (1 - α) * (U_new t - U t) ∂D.law :=
          integral_add (htQd_int.const_mul α) ((hU_new_int.sub hU_int).const_mul (1 - α))
      _ = α * ∫ t, t * (Q_new t - Q t) ∂D.law + (1 - α) * ∫ t, (U_new t - U t) ∂D.law := by
          rw [integral_const_mul, integral_const_mul]
      _ = α * ∫ t in Set.Icc θ b, t * (W_star t - U t) ∂D.law := by rw [hU_diff0, mul_zero, add_zero, hQ_diff_eq]
  have hsc_pos : ∀ x ∈ Set.Icc θ b, ∀ y ∈ Set.Icc θ b, x ≤ y →
      0 < W_star x - U x → 0 ≤ W_star y - U y := by
    intro x hx y hy hxy hpos
    have hx_gt_s : s_star < x := by
      by_contra hle; push Not at hle
      have hWs_x : W_star x = U θ := by
        dsimp [W_star, pieceW_6]
        have h1 : U θ + η * (x - s_star) ≤ U θ := by nlinarith only [hη, hle]
        rw [min_eq_right (h1.trans (by linarith only [(hU_lip θ hθ b hb_icc hθb.le).1])), max_eq_left h1]
      have hx_icc : x ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hx.1, hx.2.trans hb_icc.2⟩
      have hUx : U θ ≤ U x := sub_nonneg.mp (hU_lip θ hθ x hx_icc hx.1).1
      linarith only [hWs_x, hUx, hpos]
    rcases le_or_gt y (s_star + L) with hy_hi | hy_hi
    · have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hy.1, hy.2.trans hb_icc.2⟩
      have hx_icc : x ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hx.1, hx.2.trans hb_icc.2⟩
      have hWs_x : W_star x = U θ + η * (x - s_star) := by
        have hx_hi : x ≤ s_star + L := hxy.trans hy_hi
        have hL_eq : η * L = U b - U θ := by dsimp [L]; field_simp
        dsimp [W_star, pieceW_6]
        rw [min_eq_right (by nlinarith only [hη, hx_hi, hL_eq]), max_eq_right (by nlinarith only [hη, hx_gt_s])]
      have hWs_y : W_star y = U θ + η * (y - s_star) := by
        have hL_eq : η * L = U b - U θ := by dsimp [L]; field_simp
        dsimp [W_star, pieceW_6]
        rw [min_eq_right (by nlinarith only [hη, hy_hi, hL_eq]), max_eq_right (by nlinarith only [hη, hx_gt_s, hxy])]
      have hlip := (hU_lip x hx_icc y hy_icc hxy).2
      linarith only [hWs_x, hWs_y, hlip, hpos]
    · have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hy.1, hy.2.trans hb_icc.2⟩
      have hWs_y : W_star y = U b := by
        have hL_eq : η * L = U b - U θ := by dsimp [L]; field_simp
        dsimp [W_star, pieceW_6]
        rw [min_eq_left (by nlinarith only [hη, hy_hi, hL_eq]), max_eq_right (by linarith only [(hU_lip θ hθ b hb_icc hθb.le).1])]
      have hUy : U y ≤ U b := sub_nonneg.mp (hU_lip y hy_icc b hb_icc hy.2).1
      linarith only [hWs_y, hUy]
  let S_pos : Set ℝ := insert b { t ∈ Set.Icc θ b | 0 < W_star t - U t }
  have hS_ne : S_pos.Nonempty := ⟨b, Or.inl rfl⟩
  have hS_bdd : BddBelow S_pos := ⟨θ, by rintro t (rfl | ht); exact hθb.le; exact ht.1.1⟩
  let c_cross := sInf S_pos
  have hc_mem : c_cross ∈ Set.Icc θ b :=
    ⟨le_csInf hS_ne (by rintro t (rfl | ht); exact hθb.le; exact ht.1.1),
      csInf_le hS_bdd (Or.inl rfl)⟩
  have hprod_nn : ∀ t ∈ Set.Icc θ b, 0 ≤ (t - c_cross) * (W_star t - U t) := by
    intro t ht
    rcases lt_trichotomy t c_cross with htc | rfl | hct
    · have ht_not : t ∉ S_pos := fun h => not_lt.mpr (csInf_le hS_bdd h) htc
      have hle0 : W_star t - U t ≤ 0 := by
        by_contra hgt; push Not at hgt
        exact ht_not (Or.inr ⟨ht, hgt⟩)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htc.le) hle0
    · simp
    · have hge0 : 0 ≤ W_star t - U t := by
        obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne hct
        rcases hr_mem with rfl | hr
        · exfalso; linarith only [ht.2, hr_lt]
        · exact hsc_pos r hr.1 t ht hr_lt.le hr.2
      exact mul_nonneg (sub_nonneg.mpr hct.le) hge0
  have hex_open_pos : ∃ a1 b1 : ℝ, θ ≤ a1 ∧ a1 < b1 ∧ b1 ≤ b ∧
      ∀ t ∈ Set.Ioo a1 b1, 0 < (t - c_cross) * (W_star t - U t) := by
    have hdiff_cont : ContinuousOn (fun t => W_star t - U t) (Set.Icc θ b) :=
      hWs.2.2.2.2.sub (hU_cont.mono (Set.Icc_subset_Icc hθ.1 hb_icc.2))
    have hne_c : ∃ t1 ∈ Set.Icc θ b, t1 ≠ c_cross ∧ W_star t1 ≠ U t1 := by
      by_cases htc : t0 = c_cross
      · have h0lt : 0 < |W_star t0 - U t0| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ht0_ne))
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hdiff_cont t0 ht0_mem (|W_star t0 - U t0| / 2) (by positivity)
        have ht0_eq_or : t0 < b ∨ θ < t0 := by
          rcases eq_or_lt_of_le ht0_mem.2 with heq | hlt
          · exfalso; rw [heq, hWs.2.1] at ht0_ne; exact ht0_ne rfl
          · exact Or.inl hlt
        rcases ht0_eq_or with hlt_b | hgt_θ
        · let t1 := min b (t0 + δ / 2)
          have ht1_mem : t1 ∈ Set.Icc θ b := ⟨ht0_mem.1.trans (le_min hlt_b.le (by linarith only [hδ_pos])), min_le_left _ _⟩
          have ht1_gt : t0 < t1 := lt_min hlt_b (by linarith only [hδ_pos])
          have hdist : dist t1 t0 < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
            linarith only [min_le_right b (t0 + δ / 2), hδ_pos]
          have hd := hδ t1 ht1_mem hdist
          rw [Real.dist_eq, abs_lt] at hd
          refine ⟨t1, ht1_mem, fun h => ht1_gt.ne' (h.trans htc.symm), fun heq => ?_⟩
          rw [heq, sub_self, zero_sub] at hd
          have hchoice := abs_choice (W_star t0 - U t0)
          rcases hchoice with h_abs | h_abs <;> linarith only [hd.1, hd.2, h0lt, h_abs]
        · let t1 := max θ (t0 - δ / 2)
          have ht1_mem : t1 ∈ Set.Icc θ b := ⟨le_max_left _ _, max_le hθb.le (by linarith only [ht0_mem.2, hδ_pos])⟩
          have ht1_lt : t1 < t0 := max_lt hgt_θ (by linarith only [hδ_pos])
          have hdist : dist t1 t0 < δ := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht1_lt)]
            linarith only [le_max_right θ (t0 - δ / 2), hδ_pos]
          have hd := hδ t1 ht1_mem hdist
          rw [Real.dist_eq, abs_lt] at hd
          refine ⟨t1, ht1_mem, fun h => ht1_lt.ne (h.trans htc.symm), fun heq => ?_⟩
          rw [heq, sub_self, zero_sub] at hd
          have hchoice := abs_choice (W_star t0 - U t0)
          rcases hchoice with h_abs | h_abs <;> linarith only [hd.1, hd.2, h0lt, h_abs]
      · exact ⟨t0, ht0_mem, htc, Ne.symm ht0_ne⟩
    obtain ⟨t1, ht1_mem, ht1_ne, ht1_diff⟩ := hne_c
    have ht1_pos : 0 < (t1 - c_cross) * (W_star t1 - U t1) := by
      have hnn := hprod_nn t1 ht1_mem
      refine lt_of_le_of_ne hnn (fun heq => ?_)
      rcases mul_eq_zero.mp heq.symm with h1 | h2
      · exact ht1_ne (sub_eq_zero.mp h1)
      · exact ht1_diff (sub_eq_zero.mp h2)
    have hprod_cont : ContinuousOn (fun t => (t - c_cross) * (W_star t - U t)) (Set.Icc θ b) :=
      (continuousOn_id.sub continuousOn_const).mul hdiff_cont
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hprod_cont t1 ht1_mem
      (((t1 - c_cross) * (W_star t1 - U t1)) / 2) (by positivity)
    let a1 := max θ (t1 - δ / 2)
    let b1 := min b (t1 + δ / 2)
    have ha1_b1 : a1 < b1 := by
      have h1 : θ < b := hθb
      have h2 : θ < t1 + δ / 2 := by linarith only [ht1_mem.1, hδ_pos]
      have h3 : t1 - δ / 2 < b := by linarith only [ht1_mem.2, hδ_pos]
      have h4 : t1 - δ / 2 < t1 + δ / 2 := by linarith only [hδ_pos]
      exact max_lt (lt_min h1 h2) (lt_min h3 h4)
    refine ⟨a1, b1, le_max_left _ _, ha1_b1, min_le_left _ _, fun t ht => ?_⟩
    have ht_mem : t ∈ Set.Icc θ b := ⟨(le_max_left _ _).trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have hdist : dist t t1 < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1, le_max_right θ (t1 - δ / 2)],
        by linarith [ht.2, min_le_right b (t1 + δ / 2)]⟩
    have hd := hδ t ht_mem hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith only [hd.1, ht1_pos]
  obtain ⟨a1, b1, hθa1, ha1b1, hb1b, hpos_on⟩ := hex_open_pos
  have hint_Ws_U : ∫ t in Set.Icc θ b, (W_star t - U t) ∂D.law = 0 := by
    rw [integral_sub hW_int_s hU_int.integrableOn]
    exact sub_eq_zero.mpr hs_star_eq
  have htW_int : IntegrableOn (fun t => (t - c_cross) * (W_star t - U t)) (Set.Icc θ b) D.law := by
    have hcont_prod : ContinuousOn (fun t => (t - c_cross) * (W_star t - U t)) (Set.Icc θ b) :=
      (continuousOn_id.sub continuousOn_const).mul
        (hWs.2.2.2.2.sub (hU_cont.mono (Set.Icc_subset_Icc hθ.1 hb_icc.2)))
    have hc_meas : AEStronglyMeasurable (fun t => (t - c_cross) * (W_star t - U t)) (D.law.restrict (Set.Icc θ b)) :=
      hcont_prod.aestronglyMeasurable measurableSet_Icc
    refine Integrable.of_bound hc_meas ((max |θ| |b| + |c_cross|) * 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs, abs_mul]
    have ht_bd : |t - c_cross| ≤ max |θ| |b| + |c_cross| := by
      have ht1 : |t| ≤ max |θ| |b| := by
        rw [abs_le]
        exact ⟨by linarith only [neg_abs_le θ, le_max_left |θ| |b|, ht.1],
          ht.2.trans ((le_abs_self b).trans (le_max_right |θ| |b|))⟩
      calc |t - c_cross| ≤ |t| + |c_cross| := abs_sub _ _
        _ ≤ max |θ| |b| + |c_cross| := by linarith only [ht1]
    have hW_bd : |W_star t - U t| ≤ 2 := by
      have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans ht.1, ht.2.trans hb_icc.2⟩
      have hW_b1 := hWs.2.2.1 t ht
      have hUθ_nn : 0 ≤ U θ := le_trans hU_lo_nn (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ hθ hθ.1).1)
      have hUb_le : U b ≤ 1 := (hU_le_Q b hb_icc).trans (hQ_b b hb_icc).2
      have hU_b := hU_bd t ht_icc
      rw [abs_le] at hU_b ⊢
      exact ⟨by linarith only [hW_b1.1, hUθ_nn, hU_b.2], by linarith only [hW_b1.2, hUb_le, hU_b.1]⟩
    exact mul_le_mul ht_bd hW_bd (abs_nonneg _) (by positivity)
  have hpos_prod_int : 0 < ∫ t in Set.Icc θ b, (t - c_cross) * (W_star t - U t) ∂D.law := by
    have hpos_oo_int : 0 < ∫ t in Set.Ioo a1 b1, (t - c_cross) * (W_star t - U t) ∂D.law := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Set.Ioo a1 b1 ⊆ Function.support (fun t => (t - c_cross) * (W_star t - U t)) ∩ Set.Ioo a1 b1 :=
          fun t ht => ⟨ne_of_gt (hpos_on t ht), ht⟩
        exact (hpos_oo a1 b1 (hθ.1.trans hθa1) ha1b1 (hb1b.trans hb_icc.2)).trans_le (measure_mono hsub)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hpos_on t ht).le
      · exact htW_int.mono_set (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hθa1 hb1b))
    have hle_set : ∫ t in Set.Ioo a1 b1, (t - c_cross) * (W_star t - U t) ∂D.law ≤
        ∫ t in Set.Icc θ b, (t - c_cross) * (W_star t - U t) ∂D.law := by
      refine setIntegral_mono_set htW_int ?_ (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hθa1 hb1b)).eventuallyLE
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hprod_nn t ht
    linarith only [hpos_oo_int, hle_set]
  have heq_t_prod : ∫ t in Set.Icc θ b, t * (W_star t - U t) ∂D.law =
      ∫ t in Set.Icc θ b, (t - c_cross) * (W_star t - U t) ∂D.law := by
    have heq_fun : ∫ t in Set.Icc θ b, t * (W_star t - U t) ∂D.law =
        ∫ t in Set.Icc θ b, ((t - c_cross) * (W_star t - U t) + c_cross * (W_star t - U t)) ∂D.law :=
      setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
    rw [heq_fun, integral_add htW_int
      (show IntegrableOn (fun t => c_cross * (W_star t - U t)) (Set.Icc θ b) D.law from
        (hW_int_s.sub hU_int.integrableOn).const_mul c_cross),
      integral_const_mul, hint_Ws_U, mul_zero, add_zero]
  have hlt_obj : obj D α Q U < obj D α Q_new U_new := by
    have : 0 < obj D α Q_new U_new - obj D α Q U := by
      rw [hobj_sub, heq_t_prod]
      exact mul_pos hα.1 hpos_prod_int
    linarith only [this]
  linarith only [hlt_obj, hopt.2 Q_new U_new hadm_new]

private lemma lemma_6_aux (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U)
    (θ : ℝ) (hθ : θ ∈ Set.Icc D.lo D.hi)
    (hslack : cumAlloc D Q θ - cumAlloc D (QE D n k) θ < 0) :
    U θ = Q θ ∧
      (HasDerivWithinAt U η (Set.Ici θ) θ ∨ HasDerivWithinAt U 0 (Set.Ici θ) θ) := by
  have hUQ : U θ = Q θ := partA_6 D n k η α hk hkn hη hα Q U hopt θ hθ hslack
  refine ⟨hUQ, ?_⟩
  rcases hopt.1 with ⟨hQ_b, hQ_mono, hCIF, hIC⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, hIC3⟩
  rcases QE_props_6 D n k hk hkn with ⟨hQE_cont, hQE_b, _, _, _⟩
  rcases law_props_6 D with ⟨hlaw_univ, hcompl, hcount, hpos_oo⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  have hU_cont : ContinuousOn U (Set.Icc D.lo D.hi) :=
    continuousOn_of_ICcond_6 D η hη Q U ⟨hU_lip, hU_le_Q, hIC3⟩
  have hU_lo_nn : 0 ≤ U D.lo := opt_U_lo_nonneg_6 D η α hη hα n k Q U hopt
  have hQ_aesm : AEStronglyMeasurable Q D.law := aesm_of_monotoneOn_6 D Q hQ_mono
  have hQ_int : Integrable Q D.law :=
    integrable_of_bound_ae_6 D Q hQ_aesm 1 zero_le_one fun t ht => by
      rw [abs_of_nonneg (hQ_b t ht).1]; exact (hQ_b t ht).2
  have hQE_int : Integrable (QE D n k) D.law :=
    integrable_of_bound_ae_6 D (QE D n k) (aesm_of_continuousOn_6 D (QE D n k) hQE_cont)
      1 zero_le_one fun t ht => by rw [abs_of_nonneg (hQE_b t ht).1]; exact (hQE_b t ht).2
  rcases cumAlloc_props_6 D Q hQ_int 1 zero_le_one
    (fun t ht => by rw [abs_of_nonneg (hQ_b t ht).1]; exact (hQ_b t ht).2) with
    ⟨hcumQ_hi, _, hcumQ_cont⟩
  rcases cumAlloc_props_6 D (QE D n k) hQE_int 1 zero_le_one
    (fun t ht => by rw [abs_of_nonneg (hQE_b t ht).1]; exact (hQE_b t ht).2) with
    ⟨hcumQE_hi, _, hcumQE_cont⟩
  have hθ_lt_hi : θ < D.hi := lt_of_le_of_ne hθ.2 (fun heq => by
    rw [heq, hcumQ_hi, hcumQE_hi] at hslack; linarith)
  have hex_b0 : ∃ b0, θ < b0 ∧ b0 ≤ D.hi ∧
      ∀ t ∈ Set.Icc θ b0, cumAlloc D Q t - cumAlloc D (QE D n k) t < 0 := by
    have hc : ContinuousOn (fun t => cumAlloc D (QE D n k) t - cumAlloc D Q t) (Set.Icc D.lo D.hi) :=
      hcumQE_cont.sub hcumQ_cont
    set g0 := cumAlloc D (QE D n k) θ - cumAlloc D Q θ
    have hg0_pos : 0 < g0 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hc θ hθ (g0 / 2) (by linarith)
    refine ⟨min D.hi (θ + δ / 2), lt_min hθ_lt_hi (by linarith), min_le_left _ _, fun t ht => ?_⟩
    have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
    have hdist : dist t θ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2, min_le_right D.hi (θ + δ / 2)]
    have hd := hδ t ht_icc hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨b0, hθb0, hb0hi, hcum_b0⟩ := hex_b0
  have hex_mgap : ∃ m_gap : ℝ, 0 < m_gap ∧
      ∀ t ∈ Set.Icc θ b0, m_gap ≤ cumAlloc D (QE D n k) t - cumAlloc D Q t := by
    have hsub : Set.Icc θ b0 ⊆ Set.Icc D.lo D.hi := Set.Icc_subset_Icc hθ.1 hb0hi
    have hc := (hcumQE_cont.sub hcumQ_cont).mono hsub
    obtain ⟨t_min, ht_min_mem, ht_min⟩ := isCompact_Icc.exists_isMinOn ⟨θ, le_rfl, hθb0.le⟩ hc
    refine ⟨cumAlloc D (QE D n k) t_min - cumAlloc D Q t_min, ?_, fun t ht => ht_min ht⟩
    linarith [hcum_b0 t_min ht_min_mem]
  obtain ⟨m_gap, hm_pos, hm_le⟩ := hex_mgap
  have hex_b : ∃ b, θ < b ∧ b ≤ b0 ∧ U b - U θ ≤ m_gap := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hU_cont θ hθ (m_gap / 2) (by linarith)
    refine ⟨min b0 (θ + δ / 2), lt_min hθb0 (by linarith), min_le_left _ _, ?_⟩
    have hb_icc : min b0 (θ + δ / 2) ∈ Set.Icc D.lo D.hi :=
      ⟨hθ.1.trans (lt_min hθb0 (by linarith)).le, (min_le_left _ _).trans hb0hi⟩
    have hdist : dist (min b0 (θ + δ / 2)) θ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_min hθb0 (by linarith)))]
      linarith [min_le_right b0 (θ + δ / 2)]
    have hd := hδ _ hb_icc hdist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨b, hθb, hbb0, hUb_gap⟩ := hex_b
  have hb_icc : b ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hθb.le, hbb0.trans hb0hi⟩
  have hUQ_on : ∀ t ∈ Set.Icc θ b, U t = Q t := fun t ht =>
    partA_6 D n k η α hk hkn hη hα Q U hopt t ⟨hθ.1.trans ht.1, ht.2.trans hb_icc.2⟩
      (hcum_b0 t ⟨ht.1, ht.2.trans hbb0⟩)
  have hUθb_le := (hU_lip θ hθ b hb_icc hθb.le).1
  rcases eq_or_lt_of_le (sub_nonneg.mp hUθb_le) with heq_Ub | hlt_Ub
  · right
    have hconst : ∀ x ∈ Set.Icc θ b, U x = U θ := fun x hx => by
      have hx_icc : x ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans hx.1, hx.2.trans hb_icc.2⟩
      have h1 : U θ ≤ U x := sub_nonneg.mp (hU_lip θ hθ x hx_icc hx.1).1
      have h2 : U x ≤ U b := sub_nonneg.mp (hU_lip x hx_icc b hb_icc hx.2).1
      linarith
    have hev : U =ᶠ[nhdsWithin θ (Set.Ici θ)] (fun _ => U θ) := by
      rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨b - θ, sub_pos.mpr hθb, fun x hx => ?_⟩
      have hx_ball : |x - θ| < b - θ := by simpa [Real.dist_eq] using hx.1
      have hx_le : x ≤ b := by linarith [(abs_lt.mp hx_ball).2]
      exact hconst x ⟨hx.2, hx_le⟩
    exact (hasDerivWithinAt_const θ (Set.Ici θ) (U θ)).congr_of_eventuallyEq hev rfl
  · have hUb_pos : 0 < U b - U θ := sub_pos.mpr hlt_Ub
    let L := (U b - U θ) / η
    have hL_pos : 0 < L := div_pos hUb_pos hη
    have hL_le : L ≤ b - θ := by
      rw [div_le_iff₀ hη]
      linarith [(hU_lip θ hθ b hb_icc hθb.le).2]
    have hθ_ble : θ ≤ b - L := by linarith
    have hble_lt : b - L < b := by linarith
    let W : ℝ → ℝ → ℝ := pieceW_6 (U θ) (U b) η
    have hW_lip_s : ∀ s1 s2 t, |W s1 t - W s2 t| ≤ η * |s1 - s2| := by
      intro s1 s2 t
      have hhalf : ∀ a1 a2, W a1 t ≤ W a2 t + η * |a1 - a2| := by
        intro a1 a2
        dsimp [W, pieceW_6]
        refine max_le (le_trans (le_max_left _ _) (le_add_of_nonneg_right (by positivity))) ?_
        refine le_trans (min_le_min le_rfl (show U θ + η * (t - a1) ≤ U θ + η * (t - a2) + η * |a1 - a2| by
          have : -(a1 - a2) ≤ |a1 - a2| := neg_le_abs _
          nlinarith)) ?_
        rcases le_total (U b) (U θ + η * (t - a2)) with hle | hle
        · have h1 : min (U b) (U θ + η * (t - a2)) = U b := min_eq_left hle
          have h2 : min (U b) (U θ + η * (t - a2) + η * |a1 - a2|) ≤ U b := min_le_left _ _
          have h3 : U b ≤ max (U θ) (min (U b) (U θ + η * (t - a2))) := by
            calc U b = min (U b) (U θ + η * (t - a2)) := h1.symm
              _ ≤ max (U θ) (min (U b) (U θ + η * (t - a2))) := le_max_right _ _
          linarith [show 0 ≤ η * |a1 - a2| by positivity]
        · have h1 : min (U b) (U θ + η * (t - a2)) = U θ + η * (t - a2) := min_eq_right hle
          have h2 : min (U b) (U θ + η * (t - a2) + η * |a1 - a2|) ≤ U θ + η * (t - a2) + η * |a1 - a2| := min_le_right _ _
          have h3 : U θ + η * (t - a2) ≤ max (U θ) (min (U b) (U θ + η * (t - a2))) := by
            calc U θ + η * (t - a2) = min (U b) (U θ + η * (t - a2)) := h1.symm
              _ ≤ max (U θ) (min (U b) (U θ + η * (t - a2))) := le_max_right _ _
          linarith
      rw [abs_le]
      have h_rev := hhalf s2 s1
      rw [abs_sub_comm] at h_rev
      exact ⟨by linarith, by linarith [hhalf s1 s2]⟩
    have hW_props : ∀ s ∈ Set.Icc θ (b - L),
        W s θ = U θ ∧ W s b = U b ∧
        (∀ t ∈ Set.Icc θ b, U θ ≤ W s t ∧ W s t ≤ U b) ∧
        (∀ x ∈ Set.Icc θ b, ∀ y ∈ Set.Icc θ b, x ≤ y → 0 ≤ W s y - W s x ∧ W s y - W s x ≤ η * (y - x)) ∧
        ContinuousOn (W s) (Set.Icc θ b) := by
      intro s hs
      have hθs : U θ + η * (θ - s) ≤ U θ := by nlinarith [hs.1]
      have hsb : U b ≤ U θ + η * (b - s) := by
        have h1 : L ≤ b - s := by linarith [hs.2]
        have h2 : U b - U θ = η * L := by dsimp [L]; field_simp
        nlinarith
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp [W, pieceW_6]; rw [min_eq_right (hθs.trans (by linarith))]; exact max_eq_left hθs
      · dsimp [W, pieceW_6]; rw [min_eq_left hsb]; exact max_eq_right (by linarith)
      · intro t _
        dsimp [W, pieceW_6]
        refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      · intro x _ y _ hxy
        constructor
        · dsimp [W, pieceW_6]
          refine sub_nonneg.mpr (max_le (le_max_left _ _) (le_trans (min_le_min le_rfl (by nlinarith)) (le_max_right _ _)))
        · have hsub : W s y - W s x ≤ η * (y - x) := by
            have h1 : min (U b) (U θ + η * (y - s)) ≤ min (U b) (U θ + η * (x - s)) + η * (y - x) := by
              rcases le_total (U b) (U θ + η * (x - s)) with hle | hle
              · rw [min_eq_left hle]; linarith [min_le_left (U b) (U θ + η * (y - s)), show 0 ≤ η * (y - x) by nlinarith]
              · rw [min_eq_right hle]; linarith [min_le_right (U b) (U θ + η * (y - s))]
            dsimp [W, pieceW_6]
            refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
            · linarith [le_max_left (U θ) (min (U b) (U θ + η * (x - s))), show 0 ≤ η * (y - x) by nlinarith]
            · linarith [le_max_right (U θ) (min (U b) (U θ + η * (x - s)))]
          exact hsub
      · dsimp [W, pieceW_6]
        exact (continuous_const.max (continuous_const.min
          (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))))).continuousOn
    let G : ℝ → ℝ := fun s => ∫ t in Set.Icc θ b, W s t ∂D.law
    have hW_int : ∀ s ∈ Set.Icc θ (b - L), IntegrableOn (W s) (Set.Icc θ b) D.law := by
      intro s hs
      have hc : Continuous (W s) := by
        dsimp [W, pieceW_6]
        exact continuous_const.max (continuous_const.min
          (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))))
      refine Integrable.of_bound hc.aestronglyMeasurable (max |U θ| |U b|) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_le]
      have hb_t := (hW_props s hs).2.2.1 t ht
      exact ⟨by linarith [neg_abs_le (U θ), le_max_left |U θ| |U b|],
        hb_t.2.trans ((le_abs_self (U b)).trans (le_max_right |U θ| |U b|))⟩
    have hG_cont : ContinuousOn G (Set.Icc θ (b - L)) := by
      rw [Metric.continuousOn_iff]
      intro s1 hs1 ε hε
      refine ⟨ε / (η + 1), div_pos hε (by positivity), fun s2 hs2 hs12 => ?_⟩
      rw [Real.dist_eq] at hs12 ⊢
      have hsub_eq : G s1 - G s2 = ∫ t in Set.Icc θ b, (W s1 t - W s2 t) ∂D.law := by
        dsimp [G]; exact (integral_sub (hW_int s1 hs1) (hW_int s2 hs2)).symm
      have habs : |G s1 - G s2| ≤ η * |s1 - s2| := by
        rw [hsub_eq]
        calc |∫ t in Set.Icc θ b, (W s1 t - W s2 t) ∂D.law|
            = ‖∫ t in Set.Icc θ b, (W s1 t - W s2 t) ∂D.law‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ t in Set.Icc θ b, ‖W s1 t - W s2 t‖ ∂D.law := norm_integral_le_integral_norm _
          _ ≤ ∫ _ in Set.Icc θ b, (η * |s1 - s2|) ∂D.law := by
              refine setIntegral_mono_on ((hW_int s1 hs1).sub (hW_int s2 hs2)).norm
                (integrable_const (η * |s1 - s2|) |>.integrableOn) measurableSet_Icc fun t _ => ?_
              simpa [Real.norm_eq_abs] using hW_lip_s s1 s2 t
          _ ≤ η * |s1 - s2| := by
              simp [Measure.real]
              exact mul_le_of_le_one_left (by positivity)
                ((ENNReal.toReal_mono (measure_ne_top D.law _) (measure_mono (Set.subset_univ _))).trans_eq
                  (by simp [hlaw_univ]))
      have hlt : η * |s1 - s2| < ε := by
        have h1 : |s1 - s2| < ε / (η + 1) := by simpa [abs_sub_comm] using hs12
        calc η * |s1 - s2| ≤ η * (ε / (η + 1)) := by nlinarith [h1]
          _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      rw [abs_sub_comm] at habs
      linarith
    have hU_aesm : AEStronglyMeasurable U D.law := aesm_of_continuousOn_6 D U hU_cont
    have hU_bd : ∀ t ∈ Set.Icc D.lo D.hi, |U t| ≤ 1 := fun t ht => by
      have h1 : 0 ≤ U t := le_trans hU_lo_nn (sub_nonneg.mp (hU_lip D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) t ht ht.1).1)
      rw [abs_of_nonneg h1]; exact (hU_le_Q t ht).trans (hQ_b t ht).2
    have hU_int : Integrable U D.law := integrable_of_bound_ae_6 D U hU_aesm 1 zero_le_one hU_bd
    have hU_le_Wθ : ∀ t ∈ Set.Icc θ b, U t ≤ W θ t := fun t ht => by
      have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans ht.1, ht.2.trans hb_icc.2⟩
      have h1 : U t ≤ U b := sub_nonneg.mp (hU_lip t ht_icc b hb_icc ht.2).1
      have h2 : U t ≤ U θ + η * (t - θ) := by linarith [(hU_lip θ hθ t ht_icc ht.1).2]
      dsimp [W, pieceW_6]
      exact le_trans (le_min h1 h2) (le_max_right _ _)
    have hWbl_le_U : ∀ t ∈ Set.Icc θ b, W (b - L) t ≤ U t := fun t ht => by
      have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨hθ.1.trans ht.1, ht.2.trans hb_icc.2⟩
      have h1 : U θ ≤ U t := sub_nonneg.mp (hU_lip θ hθ t ht_icc ht.1).1
      have h2 : U θ + η * (t - (b - L)) ≤ U t := by
        have hL_eq : η * L = U b - U θ := by dsimp [L]; field_simp
        have hlip := (hU_lip t ht_icc b hb_icc ht.2).2
        nlinarith
      dsimp [W, pieceW_6]
      exact max_le h1 (le_trans (min_le_right _ _) h2)
    have hG_lo : ∫ t in Set.Icc θ b, U t ∂D.law ≤ G θ :=
      setIntegral_mono_on hU_int.integrableOn (hW_int θ ⟨le_rfl, hθ_ble⟩) measurableSet_Icc hU_le_Wθ
    have hG_hi : G (b - L) ≤ ∫ t in Set.Icc θ b, U t ∂D.law :=
      setIntegral_mono_on (hW_int (b - L) ⟨hθ_ble, le_rfl⟩) hU_int.integrableOn measurableSet_Icc hWbl_le_U
    have hex_s : ∃ s_star ∈ Set.Icc θ (b - L), G s_star = ∫ t in Set.Icc θ b, U t ∂D.law :=
      intermediate_value_Icc' hθ_ble hG_cont ⟨hG_hi, hG_lo⟩
    obtain ⟨s_star, hs_star_mem, hs_star_eq⟩ := hex_s
    let W_star := W s_star
    have hWs := hW_props s_star hs_star_mem
    have hθQ_int : Integrable (fun t => α * t * Q t) D.law := by
      have ha : AEStronglyMeasurable (fun t => α * t * Q t) D.law :=
        ((continuous_const.mul continuous_id).aestronglyMeasurable).mul hQ_aesm
      refine integrable_of_bound_ae_6 D _ ha (|α| * max |D.lo| |D.hi|) (by positivity) fun t ht => ?_
      rw [abs_mul, abs_mul]
      have hθ_bd : |t| ≤ max |D.lo| |D.hi| := by
        rw [abs_le]
        exact ⟨by linarith only [neg_abs_le D.lo, le_max_left |D.lo| |D.hi|, ht.1],
          ht.2.trans ((le_abs_self D.hi).trans (le_max_right |D.lo| |D.hi|))⟩
      have hQb : |Q t| ≤ 1 := by rw [abs_of_nonneg (hQ_b t ht).1]; exact (hQ_b t ht).2
      calc |α| * |t| * |Q t| ≤ |α| * max |D.lo| |D.hi| * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hθ_bd (abs_nonneg _)) hQb (abs_nonneg _) (by positivity)
        _ = |α| * max |D.lo| |D.hi| := mul_one _
    have hU_eq_Ws : ∀ t ∈ Set.Icc θ b, U t = W_star t :=
      solution_U_eq_W_6 D n k η α hη hα Q U hopt
        hQ_aesm hQ_int hU_cont hU_lo_nn hU_bd hU_int
        θ b b0 m_gap s_star hθ hθb hb_icc hbb0 hUQ_on hm_pos hm_le hUb_gap
        hWs (hW_int s_star hs_star_mem) hs_star_eq hθQ_int
    -- Conclude right derivative from U = W_star on [θ, b]
    rcases eq_or_lt_of_le hs_star_mem.1 with h_eq | h_lt
    · left
      have hlin : ∀ x ∈ Set.Icc θ (θ + L), U x = U θ + η * (x - θ) := fun x hx => by
        have hx_b : x ∈ Set.Icc θ b := ⟨hx.1, hx.2.trans (by linarith only [hL_le])⟩
        rw [hU_eq_Ws x hx_b]
        have h1 : U θ + η * (x - θ) ≤ U b := by
          have hL_eq : η * L = U b - U θ := by dsimp [L]; field_simp
          nlinarith only [hη, hx.2, hL_eq]
        have h2 : U θ ≤ U θ + η * (x - θ) := by nlinarith only [hη, hx.1]
        dsimp [W_star, W, pieceW_6]
        rw [← h_eq, min_eq_right h1, max_eq_right h2]
      have haff_deriv : HasDerivWithinAt (fun x => U θ + η * (x - θ)) η (Set.Ici θ) θ := by
        have hid := (hasDerivWithinAt_id θ (Set.Ici θ)).sub_const θ
        have hmul := hid.const_mul η
        have hadd := (hasDerivWithinAt_const θ (Set.Ici θ) (U θ)).fun_add hmul
        simpa using hadd
      have hev : U =ᶠ[nhdsWithin θ (Set.Ici θ)] (fun x => U θ + η * (x - θ)) := by
        rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
        refine ⟨L, hL_pos, fun x hx => ?_⟩
        have hx_ball : |x - θ| < L := by simpa [Real.dist_eq] using hx.1
        have hx_le : x ≤ θ + L := by linarith only [(abs_lt.mp hx_ball).2]
        exact hlin x ⟨hx.2, hx_le⟩
      exact haff_deriv.congr_of_eventuallyEq hev (by simp)
    · right
      have hconst : ∀ x ∈ Set.Icc θ s_star, U x = U θ := fun x hx => by
        have hx_b : x ∈ Set.Icc θ b := ⟨hx.1, hx.2.trans (hs_star_mem.2.trans hble_lt.le)⟩
        rw [hU_eq_Ws x hx_b]
        have h1 : U θ + η * (x - s_star) ≤ U θ := by nlinarith only [hη, hx.2]
        dsimp [W_star, W, pieceW_6]
        rw [min_eq_right (h1.trans (by linarith only [hUb_pos])), max_eq_left h1]
      have hev : U =ᶠ[nhdsWithin θ (Set.Ici θ)] (fun _ => U θ) := by
        rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
        refine ⟨s_star - θ, sub_pos.mpr h_lt, fun x hx => ?_⟩
        have hx_ball : |x - θ| < s_star - θ := by simpa [Real.dist_eq] using hx.1
        have hx_le : x ≤ s_star := by linarith only [(abs_lt.mp hx_ball).2]
        exact hconst x ⟨hx.2, hx_le⟩
      exact (hasDerivWithinAt_const θ (Set.Ici θ) (U θ)).congr_of_eventuallyEq hev rfl

private lemma interval_pos_integral_zero_absurd_6
    (D : CHMSPricing.SpmMatroid.ValueDist)
    (hpos_oo : ∀ a b : ℝ, D.lo ≤ a → a < b → b ≤ D.hi → 0 < D.law (Set.Ioo a b))
    {f : ℝ → ℝ} (hf_int : Integrable f D.law)
    {a b : ℝ} (ha : D.lo ≤ a) (hab : a < b) (hb : b ≤ D.hi)
    (hf_pos : ∀ t ∈ Set.Ioo a b, 0 < f t)
    (hf_zero : ∫ t in Set.Ioo a b, f t ∂D.law = 0) : False := by
  have hpos : 0 < ∫ t in Set.Ioo a b, f t ∂D.law := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Set.Ioo a b ⊆ Function.support f ∩ Set.Ioo a b := fun t ht =>
        ⟨ne_of_gt (hf_pos t ht), ht⟩
      exact (hpos_oo a b ha hab hb).trans_le (measure_mono hsub)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hf_pos t ht).le
    · exact hf_int.integrableOn
  linarith only [hpos, hf_zero]

private lemma cumAlloc_eq_imp_ae_eq_QE_6
    (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ)
    (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U)
    (S : Set ℝ) (hS_sub : S ⊆ Set.Icc D.lo D.hi)
    (hS_bind : ∀ θ ∈ S, cumAlloc D Q θ - cumAlloc D (QE D n k) θ = 0) :
    ∀ᵐ θ ∂volume, θ ∈ S → Q θ = QE D n k θ := by
  rcases hopt.1 with ⟨hQ_b, hQ_mono, _, _⟩
  rcases QE_props_6 D n k hk hkn with ⟨hQE_cont, hQE_b, _, _, _⟩
  rcases law_props_6 D with ⟨hlaw_univ, _, _, hpos_oo⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  have hQ_aesm : AEStronglyMeasurable Q D.law := aesm_of_monotoneOn_6 D Q hQ_mono
  have hQ_int : Integrable Q D.law :=
    integrable_of_bound_ae_6 D Q hQ_aesm 1 zero_le_one fun θ hθ => by
      rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2
  have hQE_int : Integrable (QE D n k) D.law :=
    integrable_of_bound_ae_6 D (QE D n k) (aesm_of_continuousOn_6 D (QE D n k) hQE_cont)
      1 zero_le_one fun θ hθ => by rw [abs_of_nonneg (hQE_b θ hθ).1]; exact (hQE_b θ hθ).2
  rcases cumAlloc_props_6 D Q hQ_int 1 zero_le_one
    (fun θ hθ => by rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2) with
    ⟨_, hcumQ_sub, _⟩
  rcases cumAlloc_props_6 D (QE D n k) hQE_int 1 zero_le_one
    (fun θ hθ => by rw [abs_of_nonneg (hQE_b θ hθ).1]; exact (hQE_b θ hθ).2) with
    ⟨_, hcumQE_sub, _⟩
  let E_iso : Set ℝ := {θ ∈ S | ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, |y - θ| < δ → y = θ}
  have hE_iso_cnt : E_iso.Countable := by
    choose δ hδ_pos hδ_iso using fun (x : E_iso) => x.2.2
    have hex_q : ∀ x : E_iso, ∃ q : ℚ × ℚ, (x.1 - δ x < (q.1 : ℝ) ∧ (q.1 : ℝ) < x.1) ∧
        (x.1 < (q.2 : ℝ) ∧ (q.2 : ℝ) < x.1 + δ x) := by
      intro x
      obtain ⟨q1, hq1⟩ := exists_rat_btwn (sub_lt_self x.1 (hδ_pos x))
      obtain ⟨q2, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right x.1 (hδ_pos x))
      exact ⟨(q1, q2), hq1, hq2⟩
    choose q hq using hex_q
    have hinj : Function.Injective q := by
      intro x y hxy
      have h1 : (q x).1 = (q y).1 := congrArg Prod.fst hxy
      have h2 : (q x).2 = (q y).2 := congrArg Prod.snd hxy
      have hy_bd : |y.1 - x.1| < δ x := by
        rw [abs_lt]
        have hx1 := (hq x).1.1
        have hx2 := (hq x).2.2
        have hy1 := (hq y).1.2
        have hy2 := (hq y).2.1
        rw [← h1] at hy1
        rw [← h2] at hy2
        exact ⟨by linarith only [hx1, hy1], by linarith only [hx2, hy2]⟩
      exact Subtype.ext (hδ_iso x y.1 y.2.1 hy_bd).symm
    have hcnt : Countable E_iso := hinj.countable
    exact Set.countable_coe_iff.mp hcnt
  let Qext : ℝ → ℝ := fun t => if t ≤ D.lo then Q D.lo else if D.hi ≤ t then Q D.hi else Q t
  have hQext_mono : Monotone Qext := by
    intro x y hxy
    have hlo : D.lo ∈ Set.Icc D.lo D.hi := Set.left_mem_Icc.mpr D.lo_lt_hi.le
    have hhi : D.hi ∈ Set.Icc D.lo D.hi := Set.right_mem_Icc.mpr D.lo_lt_hi.le
    by_cases hxlo : x ≤ D.lo <;> by_cases hylo : y ≤ D.lo
    · simp [Qext, hxlo, hylo]
    · by_cases hyhi : D.hi ≤ y
      · simp only [Qext, if_pos hxlo, if_neg hylo, if_pos hyhi]
        exact hQ_mono hlo hhi D.lo_lt_hi.le
      · simp only [Qext, if_pos hxlo, if_neg hylo, if_neg hyhi]
        exact hQ_mono hlo ⟨(not_le.mp hylo).le, (not_le.mp hyhi).le⟩ (not_le.mp hylo).le
    · exfalso; exact hxlo (hxy.trans hylo)
    · by_cases hxhi : D.hi ≤ x <;> by_cases hyhi : D.hi ≤ y
      · simp [Qext, hxlo, hylo, hxhi, hyhi]
      · exfalso; exact hyhi (hxhi.trans hxy)
      · simp only [Qext, if_neg hxlo, if_neg hylo, if_neg hxhi, if_pos hyhi]
        exact hQ_mono ⟨(not_le.mp hxlo).le, (not_le.mp hxhi).le⟩ hhi (not_le.mp hxhi).le
      · simp only [Qext, if_neg hxlo, if_neg hylo, if_neg hxhi, if_neg hyhi]
        exact hQ_mono ⟨(not_le.mp hxlo).le, (not_le.mp hxhi).le⟩
          ⟨(not_le.mp hylo).le, (not_le.mp hyhi).le⟩ hxy
  let E_disc : Set ℝ := {θ ∈ Set.Ioo D.lo D.hi | ¬ ContinuousAt Q θ}
  have hE_disc_cnt : E_disc.Countable := by
    refine (hQext_mono.countable_not_continuousAt).mono ?_
    intro θ ⟨hθ_oo, hnd⟩ hcont
    apply hnd
    refine hcont.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hθ_oo.1 hθ_oo.2] with t ht
    simp only [Qext, if_neg (not_le.mpr ht.1), if_neg (not_le.mpr ht.2)]
  let E_bad : Set ℝ := E_iso ∪ E_disc ∪ {D.lo, D.hi}
  have hE_bad_cnt : E_bad.Countable :=
    (hE_iso_cnt.union hE_disc_cnt).union ((Set.countable_singleton D.hi).insert D.lo)
  have hae : ∀ᵐ θ ∂volume, θ ∉ E_bad := compl_mem_ae_iff.mpr (hE_bad_cnt.measure_zero volume)
  filter_upwards [hae] with θ hnot_bad hθS
  have hθ_icc : θ ∈ Set.Icc D.lo D.hi := hS_sub hθS
  have hθ_ne_lo : θ ≠ D.lo := fun h => hnot_bad (Or.inr (Or.inl h))
  have hθ_ne_hi : θ ≠ D.hi := fun h => hnot_bad (Or.inr (Or.inr h))
  have hθ_oo : θ ∈ Set.Ioo D.lo D.hi :=
    ⟨lt_of_le_of_ne hθ_icc.1 hθ_ne_lo.symm, lt_of_le_of_ne hθ_icc.2 hθ_ne_hi⟩
  have hQ_at : ContinuousAt Q θ := by
    by_contra hnc
    exact hnot_bad (Or.inl (Or.inr ⟨hθ_oo, hnc⟩))
  have hQE_at : ContinuousAt (QE D n k) θ :=
    hQE_cont.continuousAt (Icc_mem_nhds hθ_oo.1 hθ_oo.2)
  by_contra hne
  have h_gap_absurd : ∀ {g : ℝ → ℝ}, Integrable g D.law → ContinuousAt g θ → 0 < g θ →
      (∀ t ∈ S, ∀ s ∈ S, t < s → ∫ w in Set.Ioo t s, g w ∂D.law = 0) → False := by
    intro g hg_int hg_at hg_pos hg_zero
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_Ioo hθ_oo)
    obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousAt_iff.mp hg_at (g θ / 2) (by positivity)
    let δ := min δ1 δ2
    have hδ_pos : 0 < δ := lt_min hδ1_pos hδ2_pos
    have hex_y : ∃ y ∈ S, |y - θ| < δ ∧ y ≠ θ := by
      by_contra hnone; push Not at hnone
      exact hnot_bad (Or.inl (Or.inl ⟨hθS, δ, hδ_pos, hnone⟩))
    obtain ⟨y, hyS, hy_dist, hy_ne⟩ := hex_y
    let a := min θ y
    let b := max θ y
    have hab : a < b := by
      rcases lt_or_gt_of_ne hy_ne with h | h
      · simp [a, b, h.le, h]
      · simp [a, b, h.le, h]
    have haS : a ∈ S := by rcases le_total θ y with h | h <;> simp [a, h, hθS, hyS]
    have hbS : b ∈ S := by rcases le_total θ y with h | h <;> simp [b, h, hθS, hyS]
    have ha_icc : a ∈ Set.Icc D.lo D.hi := hS_sub haS
    have hb_icc : b ∈ Set.Icc D.lo D.hi := hS_sub hbS
    have hsub_oo : Set.Ioo a b ⊆ Metric.ball θ δ := by
      intro w hw
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hy_lt := abs_lt.mp hy_dist
      have hmin : θ - δ < a := lt_min (sub_lt_self θ hδ_pos) (by linarith only [hy_lt.1])
      have hmax : b < θ + δ := max_lt (lt_add_of_pos_right θ hδ_pos) (by linarith only [hy_lt.2])
      exact ⟨by linarith only [hw.1, hmin], by linarith only [hw.2, hmax]⟩
    refine interval_pos_integral_zero_absurd_6 D hpos_oo hg_int ha_icc.1 hab hb_icc.2 ?_
      (hg_zero a haS b hbS hab)
    intro w hw
    have hw_ball := hsub_oo hw
    have hd2 : dist (g w) (g θ) < g θ / 2 :=
      hδ2 (lt_of_lt_of_le (Metric.mem_ball.mp hw_ball) (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hd2
    linarith only [hd2.1, hg_pos]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine h_gap_absurd (show Integrable (fun w => QE D n k w - Q w) D.law from hQE_int.sub hQ_int)
      (hQE_at.sub hQ_at) (sub_pos.mpr hlt) ?_
    intro t htS s hsS hts
    have ht_icc := hS_sub htS
    have hs_icc := hS_sub hsS
    rw [integral_sub hQE_int.integrableOn hQ_int.integrableOn,
      ← hcumQE_sub t ht_icc s hs_icc hts.le, ← hcumQ_sub t ht_icc s hs_icc hts.le]
    linarith only [hS_bind t htS, hS_bind s hsS]
  · refine h_gap_absurd (show Integrable (fun w => Q w - QE D n k w) D.law from hQ_int.sub hQE_int)
      (hQ_at.sub hQE_at) (sub_pos.mpr hgt) ?_
    intro t htS s hsS hts
    have ht_icc := hS_sub htS
    have hs_icc := hS_sub hsS
    rw [integral_sub hQ_int.integrableOn hQE_int.integrableOn,
      ← hcumQ_sub t ht_icc s hs_icc hts.le, ← hcumQE_sub t ht_icc s hs_icc hts.le]
    linarith only [hS_bind t htS, hS_bind s hsS]

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    (∀ θ ∈ Set.Icc D.lo D.hi, (∃ d : ℝ, 0 < d ∧ d < η ∧ HasDerivWithinAt U d (Set.Ici θ) θ) →
        cumAlloc D Q θ - cumAlloc D (QE D n k) θ = 0) ∧
      ∀ᵐ θ ∂volume, θ ∈ Set.Icc D.lo D.hi →
        (∃ d : ℝ, 0 < d ∧ d < η ∧ HasDerivWithinAt U d (Set.Ici θ) θ) → Q θ = QE D n k θ := by
  have hpart1 : ∀ θ ∈ Set.Icc D.lo D.hi,
      (∃ d : ℝ, 0 < d ∧ d < η ∧ HasDerivWithinAt U d (Set.Ici θ) θ) →
      cumAlloc D Q θ - cumAlloc D (QE D n k) θ = 0 := by
    rintro θ hθ ⟨d, hd_pos, hd_lt, hd⟩
    have hcif : cumAlloc D Q θ ≤ cumAlloc D (QE D n k) θ := hopt.1.2.2.1 θ hθ
    refine le_antisymm (sub_nonpos.mpr hcif) ?_
    by_contra hslack; push Not at hslack
    have h6 := (lemma_6_aux D n k η α hk hkn hη hα Q U hopt θ hθ hslack).2
    haveI : (nhdsWithin θ (Set.Ici θ \ {θ})).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot,
        show Set.Ici θ \ {θ} = Set.Ioi θ by ext y; simp [lt_iff_le_and_ne], closure_Ioi]
      exact Set.mem_Ici.mpr le_rfl
    rcases h6 with h_eta | h_zero
    · have heq := tendsto_nhds_unique
        (hasDerivWithinAt_iff_tendsto_slope.mp hd)
        (hasDerivWithinAt_iff_tendsto_slope.mp h_eta)
      linarith only [hd_lt, heq]
    · have heq := tendsto_nhds_unique
        (hasDerivWithinAt_iff_tendsto_slope.mp hd)
        (hasDerivWithinAt_iff_tendsto_slope.mp h_zero)
      linarith only [hd_pos, heq]
  refine ⟨hpart1, ?_⟩
  have hae := cumAlloc_eq_imp_ae_eq_QE_6 D n k η α hk hkn hη hα Q U hopt
    {θ ∈ Set.Icc D.lo D.hi | ∃ d : ℝ, 0 < d ∧ d < η ∧ HasDerivWithinAt U d (Set.Ici θ) θ}
    (fun _ h => h.1) (fun θ h => hpart1 θ h.1 h.2)
  filter_upwards [hae] with θ hθ hθ_icc hderiv
  exact hθ ⟨hθ_icc, hderiv⟩
