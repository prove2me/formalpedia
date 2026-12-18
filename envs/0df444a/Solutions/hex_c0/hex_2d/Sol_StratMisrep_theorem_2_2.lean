-- Prove2me | solution 2 for StratMisrep.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T08:38:25.368326+00:00
-- url     : https://prove2.me/submissions/dd090e12-2391-4a00-8b3d-0579f1f13302

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
import Definitions.hex_5f.hex_d5.Def_StratMisrep_Assumption1
import Theorems.hex_66.hex_7d.Thm_StratMisrep_proposition_1

open StratMisrep Filter Topology MeasureTheory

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


private lemma setIntegral_Ioo_law_eq_2 (D : CHMSPricing.SpmMatroid.ValueDist)
    {a b : ℝ} (ha : D.lo ≤ a) (hb : b ≤ D.hi) (g : ℝ → ℝ) :
    ∫ θ in Set.Ioo a b, g θ ∂D.law = ∫ θ in Set.Ioo a b, D.f θ * g θ := by
  have hsub : Set.Ioo a b ⊆ Set.Icc D.lo D.hi := fun x hx => ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  have heq : (volume.restrict (Set.Icc D.lo D.hi)).withDensity (fun x => ENNReal.ofReal (D.f x)) =
      (volume.restrict (Set.Icc D.lo D.hi)).withDensity (fun x => ((Real.toNNReal (D.f x) : NNReal) : ENNReal)) := rfl
  rw [CHMSPricing.SpmMatroid.ValueDist.law, heq,
    setIntegral_withDensity_eq_setIntegral_smul D.f_measurable.real_toNNReal g measurableSet_Ioo]
  rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  change (Real.toNNReal (D.f x) : ℝ) * g x = D.f x * g x
  rw [Real.coe_toNNReal _ (D.f_pos x (hsub hx)).le]

private lemma cdf_hasDerivAt_on_Ioo_2 (D : CHMSPricing.SpmMatroid.ValueDist)
    {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2) :
    ∀ x ∈ Set.Ioo D.lo D.hi, HasDerivAt D.cdf (D.f x) x ∧
      ∃ d : ℝ, HasDerivAt D.f d x ∧ -b2 ≤ d := by
  have hf_cont : ContinuousOn D.f (Set.Icc D.lo D.hi) := fun x hx => by
    obtain ⟨_, _, d, hd, _⟩ := hA.2.2.2 x hx
    exact hd.continuousWithinAt
  have hf_at : ∀ x ∈ Set.Ioo D.lo D.hi, ContinuousAt D.f x := fun x hx =>
    hf_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
  intro x hx
  have hf_ii : IntervalIntegrable D.f volume D.lo x :=
    D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨hx.1.le, hx.2.le⟩)))
  have hf_smaf : StronglyMeasurableAtFilter D.f (𝓝 x) volume :=
    ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo hf_at x hx
  have hI_deriv : HasDerivAt (fun u => ∫ t in D.lo..u, D.f t) (D.f x) x :=
    intervalIntegral.integral_hasDerivAt_right hf_ii hf_smaf (hf_at x hx)
  have hcdf_eq : D.cdf =ᶠ[𝓝 x] (fun u => ∫ t in D.lo..u, D.f t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact cdf_eq_intervalIntegral_6 D ⟨hu.1.le, hu.2.le⟩
  obtain ⟨_, _, d, hd_within, hd_bd⟩ := hA.2.2.2 x ⟨hx.1.le, hx.2.le⟩
  exact ⟨hI_deriv.congr_of_eventuallyEq hcdf_eq, d, hd_within.hasDerivAt (Icc_mem_nhds hx.1 hx.2), hd_bd⟩

private lemma qe1_convexOn_2 (D : CHMSPricing.SpmMatroid.ValueDist)
    {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2)
    (n : ℕ) (hn3 : 3 ≤ n) (hn_bd : b2 ≤ ((n : ℝ) - 2) * b1lo ^ 2) :
    ConvexOn ℝ (Set.Icc D.lo D.hi) (QE D n 1) := by
  have hQE_eq : QE D n 1 = fun x => D.cdf x ^ (n - 1) := by
    ext x; simp [QE]
  rw [hQE_eq]
  have hcdf_range : ∀ x ∈ Set.Icc D.lo D.hi, 0 ≤ D.cdf x ∧ D.cdf x ≤ 1 := by
    intro x hx
    rw [cdf_eq_intervalIntegral_6 D hx]
    have h1 : IntervalIntegrable D.f volume D.lo x :=
      D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl hx)))
    have h2 : IntervalIntegrable D.f volume x D.hi :=
      D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl hx)) Set.right_mem_uIcc)
    have h0 : 0 ≤ ∫ t in D.lo..x, D.f t :=
      intervalIntegral.integral_nonneg hx.1 fun t ht => (D.f_pos t ⟨ht.1, ht.2.trans hx.2⟩).le
    have h3 : 0 ≤ ∫ t in x..D.hi, D.f t :=
      intervalIntegral.integral_nonneg hx.2 fun t ht => (D.f_pos t ⟨hx.1.trans ht.1, ht.2⟩).le
    have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [D.f_integral] at hsum
    exact ⟨h0, by linarith only [h3, hsum]⟩
  have hderiv_all := cdf_hasDerivAt_on_Ioo_2 D hA
  let g : ℝ → ℝ := fun x => ((n - 1 : ℕ) : ℝ) * D.cdf x ^ (n - 2) * D.f x
  have hpow1_deriv : ∀ x ∈ Set.Ioo D.lo D.hi, HasDerivAt (fun t => D.cdf t ^ (n - 1)) (g x) x := by
    intro x hx
    have h1 := (hderiv_all x hx).1.pow (n - 1)
    have hsub : (n - 1) - 1 = n - 2 := by omega
    rw [hsub] at h1
    exact h1
  have hderiv_eq : Set.EqOn (deriv (fun t => D.cdf t ^ (n - 1))) g (Set.Ioo D.lo D.hi) :=
    fun x hx => (hpow1_deriv x hx).deriv
  have hg_deriv : ∀ x ∈ Set.Ioo D.lo D.hi, ∃ d : ℝ, -b2 ≤ d ∧
      HasDerivAt g (((n - 1 : ℕ) : ℝ) * ((((n - 2 : ℕ) : ℝ) * D.cdf x ^ (n - 3) * D.f x) * D.f x + D.cdf x ^ (n - 2) * d)) x := by
    intro x hx
    obtain ⟨hcdf_d, d, hf_d, hd_bd⟩ := hderiv_all x hx
    have h2 := hcdf_d.pow (n - 2)
    have hsub : (n - 2) - 1 = n - 3 := by omega
    rw [hsub] at h2
    refine ⟨d, hd_bd, ?_⟩
    dsimp only [g]
    simpa only [Pi.mul_apply, Pi.pow_apply, mul_assoc] using (h2.mul hf_d).const_mul ((n - 1 : ℕ) : ℝ)
  refine convexOn_of_deriv2_nonneg (convex_Icc D.lo D.hi) ((cdf_continuousOn_6 D).pow (n - 1)) ?_ ?_ ?_
  · rw [interior_Icc]
    exact fun x hx => (hpow1_deriv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨d, _, hgd⟩ := hg_deriv x hx
    have heq_nhds : deriv (fun t => D.cdf t ^ (n - 1)) =ᶠ[𝓝 x] g := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hderiv_eq hy
    exact (hgd.congr_of_eventuallyEq heq_nhds).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    obtain ⟨d, hd_bd, hgd⟩ := hg_deriv x hx
    have heq_nhds : deriv (fun t => D.cdf t ^ (n - 1)) =ᶠ[𝓝 x] g := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hderiv_eq hy
    have hd2 : deriv (deriv (fun t => D.cdf t ^ (n - 1))) x =
        ((n - 1 : ℕ) : ℝ) * ((((n - 2 : ℕ) : ℝ) * D.cdf x ^ (n - 3) * D.f x) * D.f x + D.cdf x ^ (n - 2) * d) :=
      (hgd.congr_of_eventuallyEq heq_nhds).deriv
    change 0 ≤ deriv (deriv (fun t => D.cdf t ^ (n - 1))) x
    rw [hd2]
    have hx_icc : x ∈ Set.Icc D.lo D.hi := ⟨hx.1.le, hx.2.le⟩
    have hcdf_r := hcdf_range x hx_icc
    have hf_lo : b1lo ≤ D.f x := (hA.2.2.2 x hx_icc).1
    have hpow_eq : D.cdf x ^ (n - 2) = D.cdf x ^ (n - 3) * D.cdf x := by
      have hsucc : n - 2 = (n - 3) + 1 := by omega
      rw [hsucc, pow_succ]
    have hcomb : (((n - 2 : ℕ) : ℝ) * D.cdf x ^ (n - 3) * D.f x) * D.f x + D.cdf x ^ (n - 2) * d =
        D.cdf x ^ (n - 3) * (((n - 2 : ℕ) : ℝ) * D.f x ^ 2 + D.cdf x * d) := by
      rw [hpow_eq]; ring
    rw [hcomb]
    have hterm1 : b2 ≤ ((n - 2 : ℕ) : ℝ) * D.f x ^ 2 := by
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      rw [hcast]
      have hsq : b1lo ^ 2 ≤ D.f x ^ 2 := by nlinarith only [hA.1, hf_lo]
      have hn2_nn : 0 ≤ (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith only [this]
      exact hn_bd.trans (mul_le_mul_of_nonneg_left hsq hn2_nn)
    have hterm2 : -b2 ≤ D.cdf x * d := by
      have h1 : D.cdf x * (-b2) ≤ D.cdf x * d := mul_le_mul_of_nonneg_left hd_bd hcdf_r.1
      have h2 : -b2 ≤ D.cdf x * (-b2) := by nlinarith only [hA.2.2.1, hcdf_r.2]
      linarith only [h1, h2]
    have hpos_inner : 0 ≤ ((n - 2 : ℕ) : ℝ) * D.f x ^ 2 + D.cdf x * d := by linarith only [hterm1, hterm2]
    have hpow_nn : 0 ≤ D.cdf x ^ (n - 3) := pow_nonneg hcdf_r.1 _
    positivity

private lemma integral_QE1_le_inv_2 (D : CHMSPricing.SpmMatroid.ValueDist)
    {b1lo b1hi b2 : ℝ} (hA : Assumption1 D b1lo b1hi b2)
    (n : ℕ) (hn1 : 1 ≤ n) {a b : ℝ} (ha : D.lo ≤ a) (hab : a ≤ b) (hb : b ≤ D.hi) :
    ∫ θ in Set.Ioo a b, QE D n 1 θ ∂D.law ≤ 1 / (n : ℝ) := by
  have hQE_eq : ∀ θ, QE D n 1 θ = D.cdf θ ^ (n - 1) := fun θ => by simp [QE]
  have hcdf_r : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ D.cdf θ ∧ D.cdf θ ≤ 1 := by
    intro θ hθ
    rw [cdf_eq_intervalIntegral_6 D hθ]
    have h1 : IntervalIntegrable D.f volume D.lo θ :=
      D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl hθ)))
    have h2 : IntervalIntegrable D.f volume θ D.hi :=
      D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl hθ)) Set.right_mem_uIcc)
    have h0 : 0 ≤ ∫ t in D.lo..θ, D.f t :=
      intervalIntegral.integral_nonneg hθ.1 fun t ht => (D.f_pos t ⟨ht.1, ht.2.trans hθ.2⟩).le
    have h3 : 0 ≤ ∫ t in θ..D.hi, D.f t :=
      intervalIntegral.integral_nonneg hθ.2 fun t ht => (D.f_pos t ⟨hθ.1.trans ht.1, ht.2⟩).le
    have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
    rw [D.f_integral] at hsum
    exact ⟨h0, by linarith only [h3, hsum]⟩
  have hQE_nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ QE D n 1 θ := fun θ hθ => by
    rw [hQE_eq]; exact pow_nonneg (hcdf_r θ hθ).1 _
  have hQE_cont : ContinuousOn (QE D n 1) (Set.Icc D.lo D.hi) := by
    have : QE D n 1 = fun θ => D.cdf θ ^ (n - 1) := funext hQE_eq
    rw [this]; exact (cdf_continuousOn_6 D).pow (n - 1)
  have hQE_int : Integrable (QE D n 1) D.law :=
    integrable_of_bound_ae_6 D (QE D n 1) (aesm_of_continuousOn_6 D (QE D n 1) hQE_cont) 1 zero_le_one
      fun θ hθ => by
        rw [abs_of_nonneg (hQE_nn θ hθ), hQE_eq]
        exact pow_le_one₀ (hcdf_r θ hθ).1 (hcdf_r θ hθ).2
  have hle_all : ∫ θ in Set.Ioo a b, QE D n 1 θ ∂D.law ≤
      ∫ θ in Set.Ioo D.lo D.hi, QE D n 1 θ ∂D.law := by
    refine setIntegral_mono_set hQE_int.integrableOn ?_ (Set.Ioo_subset_Ioo ha hb).eventuallyLE
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact hQE_nn θ ⟨hθ.1.le, hθ.2.le⟩
  have hall_eq : ∫ θ in Set.Ioo D.lo D.hi, QE D n 1 θ ∂D.law = 1 / (n : ℝ) := by
    rw [setIntegral_Ioo_law_eq_2 D le_rfl le_rfl]
    have heq_fun : ∀ θ, D.f θ * QE D n 1 θ = D.cdf θ ^ (n - 1) * D.f θ := fun θ => by
      rw [hQE_eq, mul_comm]
    have hIoo_Ioc : ∫ θ in Set.Ioo D.lo D.hi, D.cdf θ ^ (n - 1) * D.f θ =
        ∫ θ in Set.Ioc D.lo D.hi, D.cdf θ ^ (n - 1) * D.f θ :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [setIntegral_congr_fun measurableSet_Ioo fun θ _ => heq_fun θ, hIoo_Ioc,
      ← intervalIntegral.integral_of_le D.lo_lt_hi.le]
    have hderiv_all := cdf_hasDerivAt_on_Ioo_2 D hA
    have hF_deriv : ∀ x ∈ Set.Ioo D.lo D.hi,
        HasDerivAt (fun t => D.cdf t ^ n / (n : ℝ)) (D.cdf x ^ (n - 1) * D.f x) x := by
      intro x hx
      have h1 := (hderiv_all x hx).1.pow n
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine (h1.div_const (n : ℝ)).congr_deriv ?_
      rw [mul_assoc, mul_div_cancel_left₀ _ hn_ne]
    have hF_cont : ContinuousOn (fun t => D.cdf t ^ n / (n : ℝ)) (Set.Icc D.lo D.hi) :=
      ((cdf_continuousOn_6 D).pow n).div_const _
    have hf_cont : ContinuousOn (fun t => D.cdf t ^ (n - 1) * D.f t) (Set.Icc D.lo D.hi) := by
      have hf_c : ContinuousOn D.f (Set.Icc D.lo D.hi) := fun x hx => by
        obtain ⟨_, _, d, hd, _⟩ := hA.2.2.2 x hx
        exact hd.continuousWithinAt
      exact ((cdf_continuousOn_6 D).pow (n - 1)).mul hf_c
    have h_ii : IntervalIntegrable (fun t => D.cdf t ^ (n - 1) * D.f t) volume D.lo D.hi :=
      hf_cont.intervalIntegrable_of_Icc D.lo_lt_hi.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le D.lo_lt_hi.le hF_cont hF_deriv h_ii]
    have hcdf_lo : D.cdf D.lo = 0 := by
      rw [cdf_eq_intervalIntegral_6 D (Set.left_mem_Icc.mpr D.lo_lt_hi.le), intervalIntegral.integral_same]
    have hcdf_hi : D.cdf D.hi = 1 := by
      rw [cdf_eq_intervalIntegral_6 D (Set.right_mem_Icc.mpr D.lo_lt_hi.le), D.f_integral]
    rw [hcdf_hi, hcdf_lo, one_pow, zero_pow (by omega), zero_div, sub_zero]
  linarith only [hle_all, hall_eq]

private lemma utility_deriv_eta_diff_2 (U : ℝ → ℝ) (η a b : ℝ) (hab : a ≤ b)
    (hcont : ContinuousOn U (Set.Icc a b))
    (hderiv : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt U η (Set.Ici θ) θ) :
    η * (b - a) ≤ U b - U a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hc_bound : ∀ c ∈ Set.Ioo a b, ∀ ε > 0, (η - ε) * (b - c) ≤ U b - U c := by
    intro c hc ε hε
    let S : Set ℝ := { t ∈ Set.Icc c b | (η - ε) * (t - c) ≤ U t - U c }
    have hS_closed : IsClosed S := by
      have hsub : Set.Icc c b ⊆ Set.Icc a b := Set.Icc_subset_Icc hc.1.le le_rfl
      have hc_diff : ContinuousOn (fun t => (η - ε) * (t - c) - (U t - U c)) (Set.Icc c b) :=
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub ((hcont.mono hsub).sub continuousOn_const)
      have hpre : S = Set.Icc c b ∩ (fun t => (η - ε) * (t - c) - (U t - U c)) ⁻¹' Set.Iic 0 := by
        ext t; simp [S]
      rw [hpre]
      exact hc_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_ne : S.Nonempty := ⟨c, ⟨le_rfl, hc.2.le⟩, by simp⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
    let m := sSup S
    have hm_mem : m ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    by_cases hmb : m = b
    · rw [← hmb]; exact hm_mem.2
    · have hm_lt : m < b := lt_of_le_of_ne hm_mem.1.2 hmb
      have hm_oo : m ∈ Set.Ioo a b := ⟨hc.1.trans_le hm_mem.1.1, hm_lt⟩
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp (hderiv m hm_oo)
      have hmem : Set.Ioo (η - ε) (η + ε) ∈ 𝓝 η := Ioo_mem_nhds (by linarith) (by linarith)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hslope.eventually hmem)
      let t1 := min b (m + δ / 2)
      have ht1_gt : m < t1 := lt_min hm_lt (by linarith)
      have ht1_le : t1 ≤ b := min_le_left _ _
      have ht1_nhds : t1 ∈ Metric.ball m δ ∩ (Set.Ici m \ {m}) := by
        refine ⟨?_, ⟨ht1_gt.le, ht1_gt.ne'⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht1_gt)]
        linarith only [min_le_right b (m + δ / 2), hδ_pos]
      have hs_gt : η - ε < slope U m t1 := (hδ ht1_nhds).1
      rw [slope_def_field] at hs_gt
      have hdiff_gt : (η - ε) * (t1 - m) < U t1 - U m := by
        rwa [lt_div_iff₀ (sub_pos.mpr ht1_gt)] at hs_gt
      have ht1_S : t1 ∈ S := ⟨⟨hm_mem.1.1.trans ht1_gt.le, ht1_le⟩, by linarith only [hm_mem.2, hdiff_gt]⟩
      exfalso; exact ht1_gt.not_ge (le_csSup hS_bdd ht1_S)
  have hc_eta : ∀ c ∈ Set.Ioo a b, η * (b - c) ≤ U b - U c := by
    intro c hc
    by_contra hlt_c; push Not at hlt_c
    have hbc_pos : 0 < b - c := sub_pos.mpr hc.2
    let ε := (η * (b - c) - (U b - U c)) / (2 * (b - c))
    have hε_pos : 0 < ε := by positivity
    have h1 := hc_bound c hc ε hε_pos
    have h2 : ε * (b - c) = (η * (b - c) - (U b - U c)) / 2 := by
      dsimp [ε]; field_simp [hbc_pos.ne']
    linarith only [h1, h2, hlt_c]
  -- Take c → a+ by continuity of U on [a, b]
  by_contra hbad; push Not at hbad
  let err := (η * (b - a) - (U b - U a)) / 2
  have herr_pos : 0 < err := by dsimp only [err]; linarith only [hbad]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont a (Set.left_mem_Icc.mpr hlt.le)
    (err / 2) (by positivity)
  let c := min ((a + b) / 2) (a + min (δ / 2) (err / (2 * (|η| + 1))))
  have hc_gt : a < c := lt_min (by linarith only [hlt])
    (lt_add_of_pos_right a (lt_min (div_pos hδ_pos two_pos) (div_pos herr_pos (by positivity))))
  have hc_lt : c < b := lt_of_le_of_lt (min_le_left _ _) (by linarith only [hlt])
  have hc_dist : dist c a < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_gt)]
    have h1 : c - a ≤ min (δ / 2) (err / (2 * (|η| + 1))) := by linarith only [min_le_right ((a + b) / 2) (a + min (δ / 2) (err / (2 * (|η| + 1))))]
    linarith only [h1, min_le_left (δ / 2) (err / (2 * (|η| + 1))), hδ_pos]
  have hd_U := hδ c ⟨hc_gt.le, hc_lt.le⟩ hc_dist
  rw [Real.dist_eq, abs_lt] at hd_U
  have hca_bd : |η| * (c - a) ≤ err / 2 := by
    have h1 : c - a ≤ err / (2 * (|η| + 1)) :=
      le_trans (by linarith only [min_le_right ((a + b) / 2) (a + min (δ / 2) (err / (2 * (|η| + 1))))]) (min_le_right _ _)
    have h2 : |η| * (c - a) ≤ |η| * (err / (2 * (|η| + 1))) := mul_le_mul_of_nonneg_left h1 (abs_nonneg η)
    have h3 : |η| * (err / (2 * (|η| + 1))) ≤ err / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [herr_pos, abs_nonneg η]
    exact h2.trans h3
  have hη_ca : η * (c - a) ≤ err / 2 := by
    have := mul_le_mul_of_nonneg_right (le_abs_self η) (sub_pos.mpr hc_gt).le
    linarith only [this, hca_bd]
  have hcb := hc_eta c ⟨hc_gt, hc_lt⟩
  have herr_eq : 2 * err = η * (b - a) - (U b - U a) := by dsimp [err]; ring
  linarith only [hcb, hd_U.1, hη_ca, herr_eq, herr_pos]

private lemma theorem_2_impl (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (b1lo b1hi b2 : ℝ)
    (hA : Assumption1 D b1lo b1hi b2) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hprop1 : ∀ n : ℕ, 1 < n → ConvexOn ℝ (Set.Icc D.lo D.hi) (QE D n 1) →
      ∀ Q U : ℝ → ℝ, IsOptimal D η α n 1 Q U → ∃ θ1 θ2 : ℝ, PropOneForm D η n 1 Q U θ1 θ2) :
    ∃ N : ℕ,
      (∀ n ≥ N, ∀ Q U : ℝ → ℝ, IsOptimal D η α n 1 Q U → ∃ θ1 θ2 : ℝ, PropOneForm D η n 1 Q U θ1 θ2) ∧
      ∀ (Qs Us : ℕ → ℝ → ℝ) (t1 t2 : ℕ → ℝ),
        (∀ n ≥ N, IsOptimal D η α n 1 (Qs n) (Us n) ∧ PropOneForm D η n 1 (Qs n) (Us n) (t1 n) (t2 n)) →
          Tendsto t1 atTop (𝓝 D.hi) := by
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 + b2 / b1lo ^ 2)
  let N := max 3 N0
  refine ⟨N, ?_, ?_⟩
  · intro n hn Q U hopt
    have hn3 : 3 ≤ n := (le_max_left 3 N0).trans hn
    have hn0 : N0 ≤ n := (le_max_right 3 N0).trans hn
    have hn_bd : b2 ≤ ((n : ℝ) - 2) * b1lo ^ 2 := by
      have h1 : 2 + b2 / b1lo ^ 2 < (n : ℝ) := hN0.trans_le (by exact_mod_cast hn0)
      have hb1_pos : 0 < b1lo ^ 2 := sq_pos_of_pos hA.1
      rw [← div_le_iff₀ hb1_pos]
      linarith only [h1]
    exact hprop1 n (by omega) (qe1_convexOn_2 D hA n hn3 hn_bd) Q U hopt
  · intro Qs Us t1 t2 hall
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := min ε ((D.hi - D.lo) / 2)
    have hδ_pos : 0 < δ := lt_min hε (div_pos (sub_pos.mpr D.lo_lt_hi) two_pos)
    have hδ_le_eps : δ ≤ ε := min_le_left _ _
    have hδ_lt_len : δ < D.hi - D.lo := by
      have := min_le_right ε ((D.hi - D.lo) / 2)
      linarith only [this, D.lo_lt_hi]
    let θ_test := D.hi - δ / 4
    have hθ_test_icc : θ_test ∈ Set.Icc D.lo D.hi :=
      ⟨by dsimp [θ_test]; linarith only [hδ_lt_len, hδ_pos], by dsimp [θ_test]; linarith only [hδ_pos]⟩
    have hcdf_test_lt : D.cdf θ_test < 1 := by
      have hsum : D.cdf θ_test + ∫ x in θ_test..D.hi, D.f x = 1 := by
        rw [cdf_eq_intervalIntegral_6 D hθ_test_icc]
        have h1 : IntervalIntegrable D.f volume D.lo θ_test :=
          D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl hθ_test_icc)))
        have h2 : IntervalIntegrable D.f volume θ_test D.hi :=
          D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl hθ_test_icc)) Set.right_mem_uIcc)
        rw [intervalIntegral.integral_add_adjacent_intervals h1 h2, D.f_integral]
      have htail_pos : 0 < ∫ x in θ_test..D.hi, D.f x := by
        have hlo_f : ∫ _ in θ_test..D.hi, b1lo ≤ ∫ x in θ_test..D.hi, D.f x := by
          refine intervalIntegral.integral_mono_on (by dsimp [θ_test]; linarith only [hδ_pos])
            intervalIntegrable_const
            (D.f_intervalIntegrable.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl hθ_test_icc)) Set.right_mem_uIcc))
            fun x hx => (hA.2.2.2 x ⟨hθ_test_icc.1.trans hx.1, hx.2⟩).1
        rw [intervalIntegral.integral_const, smul_eq_mul] at hlo_f
        have hb1_d : 0 < (D.hi - θ_test) * b1lo := mul_pos (by dsimp [θ_test]; linarith only [hδ_pos]) hA.1
        linarith only [hlo_f, hb1_d]
      linarith only [hsum, htail_pos]
    have hcdf_test_nn : 0 ≤ D.cdf θ_test := by
      rw [cdf_eq_intervalIntegral_6 D hθ_test_icc]
      exact intervalIntegral.integral_nonneg hθ_test_icc.1 fun x hx => (D.f_pos x ⟨hx.1, hx.2.trans hθ_test_icc.2⟩).le
    have hpow_lim : Tendsto (fun n : ℕ => D.cdf θ_test ^ (n - 1)) atTop (𝓝 0) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hcdf_test_nn hcdf_test_lt
      exact h0.comp (tendsto_sub_atTop_nat 1)
    obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hpow_lim (η * δ / 8) (by positivity)
    obtain ⟨N2, hN2⟩ := exists_nat_gt (2 / (η * b1lo * (δ / 2) ^ 2))
    refine ⟨max N (max N1 N2), fun n hn => ?_⟩
    have hnN : N ≤ n := (le_max_left N _).trans hn
    have hn1 : N1 ≤ n := ((le_max_left N1 N2).trans (le_max_right N _)).trans hn
    have hn2 : N2 ≤ n := ((le_max_right N1 N2).trans (le_max_right N _)).trans hn
    obtain ⟨hopt, ht1_lo, ht12, ht2_hi, _, hNE, hEff⟩ := hall n hnN
    have hn3 : 3 ≤ n := (le_max_left 3 N0).trans hnN
    have hU_cont : ContinuousOn (Us n) (Set.Icc D.lo D.hi) :=
      continuousOn_of_ICcond_6 D η hη (Qs n) (Us n) hopt.1.2.2.2
    have hU_lo_nn : 0 ≤ Us n D.lo := opt_U_lo_nonneg_6 D η α hη hα n 1 (Qs n) (Us n) hopt
    have hU_nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ Us n θ := fun θ hθ => by
      have := (hopt.1.2.2.2.1 D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le) θ hθ hθ.1).1
      linarith only [hU_lo_nn, this]
    -- Show t2 - t1 ≤ δ / 2
    have ht21_le : t2 n - t1 n ≤ δ / 2 := by
      by_contra hbig; push Not at hbig
      have hNE_int : ∫ θ in Set.Ioo (t1 n) (t2 n), Qs n θ ∂D.law =
          ∫ θ in Set.Ioo (t1 n) (t2 n), QE D n 1 θ ∂D.law := hNE.2
      have hQE_ub : ∫ θ in Set.Ioo (t1 n) (t2 n), QE D n 1 θ ∂D.law ≤ 1 / (n : ℝ) :=
        integral_QE1_le_inv_2 D hA n (by omega) ht1_lo ht12 ht2_hi
      have hQ_lb : η * b1lo * (t2 n - t1 n) ^ 2 / 2 ≤ ∫ θ in Set.Ioo (t1 n) (t2 n), Qs n θ ∂D.law := by
        rw [setIntegral_Ioo_law_eq_2 D ht1_lo ht2_hi]
        have hU_lb : ∀ θ ∈ Set.Ioo (t1 n) (t2 n), η * (θ - t1 n) ≤ Qs n θ := by
          intro θ hθ
          have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨ht1_lo.trans hθ.1.le, hθ.2.le.trans ht2_hi⟩
          have ht1_icc : t1 n ∈ Set.Icc D.lo D.hi := ⟨ht1_lo, ht12.trans ht2_hi⟩
          have hsub_icc : Set.Icc (t1 n) θ ⊆ Set.Icc (t1 n) (t2 n) := Set.Icc_subset_Icc le_rfl hθ.2.le
          have hdiff := utility_deriv_eta_diff_2 (Us n) η (t1 n) θ hθ.1.le
            (hU_cont.mono (Set.Icc_subset_Icc ht1_lo (hθ.2.le.trans ht2_hi)))
            (fun w hw => (hNE.1 w ⟨hw.1, hw.2.trans hθ.2⟩).2)
          have hUt1_nn := hU_nn (t1 n) ht1_icc
          have hQU := (hNE.1 θ hθ).1
          linarith only [hdiff, hUt1_nn, hQU]
        have hf_Q_lb : ∀ θ ∈ Set.Ioo (t1 n) (t2 n), η * b1lo * (θ - t1 n) ≤ D.f θ * Qs n θ := by
          intro θ hθ
          have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨ht1_lo.trans hθ.1.le, hθ.2.le.trans ht2_hi⟩
          have hf_lo : b1lo ≤ D.f θ := (hA.2.2.2 θ hθ_icc).1
          have hQ1 := hU_lb θ hθ
          have hQ_nn_θ : 0 ≤ Qs n θ := (hopt.1.1 θ hθ_icc).1
          have hprod : η * (θ - t1 n) * b1lo ≤ Qs n θ * D.f θ :=
            mul_le_mul hQ1 hf_lo hA.1.le hQ_nn_θ
          linarith only [hprod]
        have hint_mono : ∫ θ in Set.Ioo (t1 n) (t2 n), η * b1lo * (θ - t1 n) ≤
            ∫ θ in Set.Ioo (t1 n) (t2 n), D.f θ * Qs n θ := by
          have hI1 : IntegrableOn (fun θ => η * b1lo * (θ - t1 n)) (Set.Ioo (t1 n) (t2 n)) volume :=
            (continuous_const.mul (continuous_sub_right (t1 n))).continuousOn.integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self
          have hI2 : IntegrableOn (fun θ => D.f θ * Qs n θ) (Set.Ioo (t1 n) (t2 n)) volume := by
            let Qext : ℝ → ℝ := fun t =>
              if t ≤ D.lo then Qs n D.lo else if D.hi ≤ t then Qs n D.hi else Qs n t
            have hQext_mono : Monotone Qext := by
              intro x y hxy
              have hlo : D.lo ∈ Set.Icc D.lo D.hi := Set.left_mem_Icc.mpr D.lo_lt_hi.le
              have hhi : D.hi ∈ Set.Icc D.lo D.hi := Set.right_mem_Icc.mpr D.lo_lt_hi.le
              by_cases hxlo : x ≤ D.lo <;> by_cases hylo : y ≤ D.lo
              · simp [Qext, hxlo, hylo]
              · by_cases hyhi : D.hi ≤ y
                · simp only [Qext, if_pos hxlo, if_neg hylo, if_pos hyhi]
                  exact hopt.1.2.1 hlo hhi D.lo_lt_hi.le
                · simp only [Qext, if_pos hxlo, if_neg hylo, if_neg hyhi]
                  exact hopt.1.2.1 hlo ⟨(not_le.mp hylo).le, (not_le.mp hyhi).le⟩ (not_le.mp hylo).le
              · exfalso; exact hxlo (hxy.trans hylo)
              · by_cases hxhi : D.hi ≤ x <;> by_cases hyhi : D.hi ≤ y
                · simp [Qext, hxlo, hylo, hxhi, hyhi]
                · exfalso; exact hyhi (hxhi.trans hxy)
                · simp only [Qext, if_neg hxlo, if_neg hylo, if_neg hxhi, if_pos hyhi]
                  exact hopt.1.2.1 ⟨(not_le.mp hxlo).le, (not_le.mp hxhi).le⟩ hhi (not_le.mp hxhi).le
                · simp only [Qext, if_neg hxlo, if_neg hylo, if_neg hxhi, if_neg hyhi]
                  exact hopt.1.2.1 ⟨(not_le.mp hxlo).le, (not_le.mp hxhi).le⟩
                    ⟨(not_le.mp hylo).le, (not_le.mp hyhi).le⟩ hxy
            have hmeas_fQ : AEStronglyMeasurable (fun θ => D.f θ * Qs n θ) (volume.restrict (Set.Ioo (t1 n) (t2 n))) := by
              have h_eq : Set.EqOn (fun θ => D.f θ * Qext θ) (fun θ => D.f θ * Qs n θ) (Set.Ioo (t1 n) (t2 n)) := by
                intro θ hθ
                have hθ_oo : θ ∈ Set.Ioo D.lo D.hi := ⟨ht1_lo.trans_lt hθ.1, hθ.2.trans_le ht2_hi⟩
                simp [Qext, not_le.mpr hθ_oo.1, not_le.mpr hθ_oo.2]
              exact (D.f_measurable.mul hQext_mono.measurable).aestronglyMeasurable.restrict.congr
                (ae_restrict_of_forall_mem measurableSet_Ioo h_eq)
            refine ((continuousOn_const : ContinuousOn (fun _ : ℝ => b1hi) (Set.Icc (t1 n) (t2 n))).integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self).mono' hmeas_fQ ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
            have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨ht1_lo.trans hw.1.le, hw.2.le.trans ht2_hi⟩
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (D.f_pos w hw_icc).le (hopt.1.1 w hw_icc).1)]
            nlinarith only [(D.f_pos w hw_icc).le, (hA.2.2.2 w hw_icc).2, (hopt.1.1 w hw_icc).1, (hopt.1.1 w hw_icc).2]
          exact setIntegral_mono_on hI1 hI2 measurableSet_Ioo hf_Q_lb
        have hint_val : ∫ θ in Set.Ioo (t1 n) (t2 n), η * b1lo * (θ - t1 n) =
            η * b1lo * (t2 n - t1 n) ^ 2 / 2 := by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht12,
            intervalIntegral.integral_const_mul]
          have hF : ∀ x ∈ Set.Icc (t1 n) (t2 n),
              HasDerivAt (fun t => (t - t1 n) ^ 2 / 2) (x - t1 n) x := fun x _ => by
            simpa using (((hasDerivAt_id x).sub_const (t1 n)).pow 2).div_const 2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
            rw [Set.uIcc_of_le ht12] at hx; exact hF x hx)
            ((continuous_sub_right (t1 n)).intervalIntegrable _ _)]
          ring
        linarith only [hint_mono, hint_val]
      have hsq : (δ / 2) ^ 2 < (t2 n - t1 n) ^ 2 := by nlinarith only [hbig, hδ_pos]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have h2_bd : 2 / (η * b1lo * (δ / 2) ^ 2) < (n : ℝ) :=
        hN2.trans_le (by exact_mod_cast hn2)
      have hcontra : 1 / (n : ℝ) < η * b1lo * (δ / 2) ^ 2 / 2 := by
        rw [div_lt_div_iff₀ hn_pos two_pos]
        rw [div_lt_iff₀ (mul_pos (mul_pos hη hA.1) (sq_pos_of_pos (by positivity)))] at h2_bd
        linarith only [h2_bd]
      have hcontra2 : η * b1lo * (δ / 2) ^ 2 / 2 < η * b1lo * (t2 n - t1 n) ^ 2 / 2 := by
        have := mul_lt_mul_of_pos_left hsq (mul_pos hη hA.1)
        linarith only [this]
      linarith only [hQ_lb, hNE_int, hQE_ub, hcontra, hcontra2]
    -- Now show D.hi - δ < t1 n (hence dist (t1 n) D.hi < ε)
    have ht1_lb : D.hi - δ < t1 n := by
      by_contra hlow; push Not at hlow
      have ht2_le : t2 n ≤ D.hi - δ / 2 := by linarith only [hlow, ht21_le]
      have ht2_lt_test : t2 n < θ_test := by dsimp [θ_test]; linarith only [ht2_le, hδ_pos]
      have hU_diff := utility_deriv_eta_diff_2 (Us n) η (t2 n) θ_test ht2_lt_test.le
        (hU_cont.mono (Set.Icc_subset_Icc (ht1_lo.trans ht12) hθ_test_icc.2))
        (fun w hw => (hEff w ⟨hw.1, hw.2.trans (by dsimp [θ_test]; linarith only [hδ_pos])⟩).2.2)
      have hUt2_nn := hU_nn (t2 n) ⟨ht1_lo.trans ht12, ht2_hi⟩
      have hU_lt_QE : Us n θ_test < QE D n 1 θ_test :=
        (hEff θ_test ⟨ht2_lt_test, by dsimp [θ_test]; linarith only [hδ_pos]⟩).2.1
      have hQE_val : QE D n 1 θ_test = D.cdf θ_test ^ (n - 1) := by simp [QE]
      have hpow_lt := hN1 n hn1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hcdf_test_nn _)] at hpow_lt
      have hbig_lhs : η * δ / 4 ≤ η * (θ_test - t2 n) := by
        dsimp [θ_test]; nlinarith only [ht2_le, hη]
      have hηδ_pos : 0 < η * δ := mul_pos hη hδ_pos
      linarith only [hbig_lhs, hU_diff, hUt2_nn, hU_lt_QE, hQE_val, hpow_lt, hηδ_pos]
    rw [Real.dist_eq, abs_lt]
    have ht1_hi : t1 n ≤ D.hi := ht12.trans ht2_hi
    exact ⟨by linarith only [ht1_lb, hδ_le_eps], by linarith only [ht1_hi, hε]⟩

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η) (b1lo b1hi b2 : ℝ)
    (hA : Assumption1 D b1lo b1hi b2) (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N : ℕ,
      (∀ n ≥ N, ∀ Q U : ℝ → ℝ, IsOptimal D η α n 1 Q U → ∃ θ1 θ2 : ℝ, PropOneForm D η n 1 Q U θ1 θ2) ∧
      ∀ (Qs Us : ℕ → ℝ → ℝ) (t1 t2 : ℕ → ℝ),
        (∀ n ≥ N, IsOptimal D η α n 1 (Qs n) (Us n) ∧ PropOneForm D η n 1 (Qs n) (Us n) (t1 n) (t2 n)) →
          Tendsto t1 atTop (𝓝 D.hi) :=
  theorem_2_impl D η hη b1lo b1hi b2 hA α hα
    (fun n hn hconv Q U hopt =>
      StratMisrep.proposition_1 D n 1 η α le_rfl hn hη hconv hα Q U hopt)
