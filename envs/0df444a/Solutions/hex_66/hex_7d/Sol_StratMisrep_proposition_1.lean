-- Prove2me | solution 1 for StratMisrep.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:06:26.1412+00:00
-- url     : https://prove2.me/submissions/ed6c7f6c-4853-4373-99ca-fb9fe09ab1a9

import Mathlib
import Definitions.hex_a8.hex_04.Def_StratMisrep_Program
import Definitions.hex_7d.hex_48.Def_StratMisrep_Regions
import Theorems.hex_a0.hex_e8.Thm_StratMisrep_theorem_1

open StratMisrep
open MeasureTheory

private lemma cdf_eq_intervalIntegral_p1 (D : CHMSPricing.SpmMatroid.ValueDist)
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

private lemma cdf_strictMonoOn_p1 (D : CHMSPricing.SpmMatroid.ValueDist) :
    StrictMonoOn D.cdf (Set.Icc D.lo D.hi) := by
  intro x hx y hy hxy
  rw [cdf_eq_intervalIntegral_p1 D hx, cdf_eq_intervalIntegral_p1 D hy]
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

private lemma law_props_p1 (D : CHMSPricing.SpmMatroid.ValueDist) :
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
      cdf_strictMonoOn_p1 D ⟨ha, hab.le.trans hb⟩ ⟨ha.trans hab.le, hb⟩ hab
    have hle_b : D.law (Set.Iic b) ≠ ⊤ := measure_ne_top D.law _
    have hle_a : D.law (Set.Iic a) ≠ ⊤ := measure_ne_top D.law _
    have hsub : Set.Iic a ⊆ Set.Iic b := Set.Iic_subset_Iic.mpr hab.le
    have hdiff_eq : D.law (Set.Ioc a b) = D.law (Set.Iic b) - D.law (Set.Iic a) := by
      rw [show Set.Ioc a b = Set.Iic b \ Set.Iic a by ext x; simp [Set.mem_Ioc, Set.mem_Iic]]
      exact measure_diff hsub measurableSet_Iic.nullMeasurableSet hle_a
    have h_ioc_pos : 0 < D.law (Set.Ioc a b) := by
      rw [hdiff_eq]
      rw [tsub_pos_iff_lt]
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

private lemma cdf_continuousOn_p1 (D : CHMSPricing.SpmMatroid.ValueDist) :
    ContinuousOn D.cdf (Set.Icc D.lo D.hi) := by
  have hint_uicc : IntegrableOn D.f (Set.uIcc D.lo D.hi) volume := by
    rw [Set.uIcc_of_le D.lo_lt_hi.le]
    exact D.f_intervalIntegrable.1.congr_set_ae Ioc_ae_eq_Icc.symm
  have hcont_prim : ContinuousOn (fun x => ∫ t in D.lo..x, D.f t) (Set.Icc D.lo D.hi) := by
    simpa [Set.uIcc_of_le D.lo_lt_hi.le] using
      intervalIntegral.continuousOn_primitive_interval hint_uicc
  exact hcont_prim.congr (fun θ hθ => cdf_eq_intervalIntegral_p1 D hθ)

private lemma QE_props_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ)
    (hk : 1 ≤ k) (hkn : k < n) :
    ContinuousOn (QE D n k) (Set.Icc D.lo D.hi) ∧
      (∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ QE D n k θ ∧ QE D n k θ ≤ 1) ∧
      QE D n k D.lo = 0 ∧ QE D n k D.hi = 1 := by
  have hcont_cdf := cdf_continuousOn_p1 D
  have hcont_QE : ContinuousOn (QE D n k) (Set.Icc D.lo D.hi) := by
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact (continuousOn_const.mul ((continuousOn_const.sub hcont_cdf).pow j)).mul
      (hcont_cdf.pow (n - 1 - j))
  have hcdf_lo : D.cdf D.lo = 0 := by
    rw [cdf_eq_intervalIntegral_p1 D (Set.left_mem_Icc.mpr D.lo_lt_hi.le),
      intervalIntegral.integral_same]
  have hcdf_hi : D.cdf D.hi = 1 := by
    rw [cdf_eq_intervalIntegral_p1 D (Set.right_mem_Icc.mpr D.lo_lt_hi.le), D.f_integral]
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
    rcases law_props_p1 D with ⟨hlaw_univ, _⟩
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
  exact ⟨hcont_QE, hQE_b, hQE_lo, hQE_hi⟩

private lemma aesm_of_monotoneOn_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (f : ℝ → ℝ)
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
    have hcompl := (law_props_p1 D).2.1
    filter_upwards [ae_iff.mpr hcompl] with θ hθ_icc
    simp only [f_ext, if_neg (not_lt.mpr hθ_icc.1), if_neg (not_lt.mpr hθ_icc.2)]
  exact (hf_ext_mono.measurable.stronglyMeasurable.aestronglyMeasurable).congr hae.symm

private lemma integrable_of_bound_ae_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (f : ℝ → ℝ)
    (haesm : AEStronglyMeasurable f D.law) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ θ ∈ Set.Icc D.lo D.hi, |f θ| ≤ M) :
    Integrable f D.law := by
  rcases law_props_p1 D with ⟨hlaw_univ, hcompl, _⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  refine Integrable.of_bound haesm M ?_
  filter_upwards [ae_iff.mpr hcompl] with θ hθ_icc
  simpa [Real.norm_eq_abs] using hb θ hθ_icc

private lemma aesm_of_continuousOn_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (f : ℝ → ℝ)
    (hf_cont : ContinuousOn f (Set.Icc D.lo D.hi)) :
    AEStronglyMeasurable f D.law := by
  have hcompl := (law_props_p1 D).2.1
  have h1 : AEStronglyMeasurable f (D.law.restrict (Set.Icc D.lo D.hi)) :=
    hf_cont.aestronglyMeasurable measurableSet_Icc
  have hrestr : D.law.restrict (Set.Icc D.lo D.hi) = D.law := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr hcompl
  rwa [hrestr] at h1

private lemma const_on_Ioo_of_rightDeriv_zero_p1 (U : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hcont : ContinuousOn U (Set.Icc a b))
    (hmono : MonotoneOn U (Set.Icc a b))
    (hderiv : ∀ θ ∈ Set.Ioo a b, HasDerivWithinAt U 0 (Set.Ici θ) θ) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, U x = U y := by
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
      push Not at hgt
      have hpos : 0 < (U y - U x) / (2 * (y - x)) := div_pos (sub_pos.mpr hgt) (by linarith)
      have hb := hε_bound _ hpos
      have : ((U y - U x) / (2 * (y - x))) * (y - x) = (U y - U x) / 2 := by
        field_simp
      linarith
  have hIoo : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, U x = U y := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · exact le_antisymm (hmono (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) hxy)
        (hle x hx y hy hxy)
    · exact le_antisymm (hle y hy x hx hyx)
        (hmono (Set.Ioo_subset_Icc_self hy) (Set.Ioo_subset_Icc_self hx) hyx)
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hconst_icc : ∀ x ∈ Set.Icc a b, U x = U m := by
    intro x hx
    have hcl : closure (Set.Ioo a b) = Set.Icc a b := closure_Ioo hab.ne
    have hmems : Set.Ioo a b ⊆ {t ∈ Set.Icc a b | U t = U m} := fun t ht =>
      ⟨Set.Ioo_subset_Icc_self ht, hIoo t ht m hm⟩
    have hcl_closed : IsClosed {t ∈ Set.Icc a b | U t = U m} := by
      have hpre : {t ∈ Set.Icc a b | U t = U m} = Set.Icc a b ∩ (fun t => U t - U m) ⁻¹' {0} := by
        ext t; simp [sub_eq_zero]
      rw [hpre]
      exact (hcont.sub continuousOn_const).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hcl_sub : closure (Set.Ioo a b) ⊆ {t ∈ Set.Icc a b | U t = U m} :=
      hcl_closed.closure_subset_iff.mpr hmems
    rw [hcl] at hcl_sub
    exact (hcl_sub hx).2
  intro x hx y hy
  rw [hconst_icc x hx, hconst_icc y hy]

noncomputable def formula2With_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ)
    (Q : ℝ → ℝ) (u θ : ℝ) : ℝ :=
  min (u + η * (θ - D.lo)) (sInf ((fun t => Q t + η * (θ - t)) '' Set.Icc D.lo θ))

private lemma formula2With_ICcond_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η)
    (Q : ℝ → ℝ) (hQ_nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ Q θ)
    (hQ_mono : MonotoneOn Q (Set.Icc D.lo D.hi))
    (u : ℝ) (hu_nn : 0 ≤ u) (hu_le : u ≤ Q D.lo) :
    ICcond D η Q (formula2With_p1 D η Q u) := by
  set U := formula2With_p1 D η Q u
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
    · simp only [sub_nonneg, U, formula2With_p1]
      refine le_min ?_ ?_
      · have : u + η * (x - D.lo) ≤ u + η * (y - D.lo) := by nlinarith
        exact (min_le_left _ _).trans this
      · refine le_csInf ⟨_, ⟨y, ⟨hy.1, le_rfl⟩, rfl⟩⟩ ?_
        rintro _ ⟨t, ht, rfl⟩
        rcases le_or_gt t x with htx | hxt
        · have h1 := csInf_le (hBdd x hx) ⟨t, ⟨ht.1, htx⟩, rfl⟩
          have h2 : Q t + η * (x - t) ≤ Q t + η * (y - t) := by nlinarith
          exact (min_le_right _ _).trans (h1.trans h2)
        · have hUx : U x ≤ Q x := by
            simpa [U] using hle_t x hx x ⟨hx.1, le_rfl⟩
          have hQx : Q x ≤ Q t + η * (y - t) := by
            have := hQ_mono hx ⟨ht.1, ht.2.trans hy.2⟩ hxt.le
            have : 0 ≤ η * (y - t) := mul_nonneg hη.le (sub_nonneg.mpr ht.2)
            linarith
          exact hUx.trans hQx
    · have hsub : U y - η * (y - x) ≤ U x := by
        simp only [U, formula2With_p1]
        refine le_min ?_ ?_
        · have h1 : min (u + η * (y - D.lo))
              (sInf ((fun t => Q t + η * (y - t)) '' Set.Icc D.lo y)) ≤
              u + η * (y - D.lo) := min_le_left _ _
          linarith
        · refine le_csInf ⟨_, ⟨x, ⟨hx.1, le_rfl⟩, rfl⟩⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          have hyt := hle_t y hy t ⟨ht.1, ht.2.trans hxy⟩
          have hgoal : U y ≤ Q t + η * (y - t) := hyt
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
        simp only [U, formula2With_p1]
        refine le_min ?_ ?_
        · have hU_le_u : U θ ≤ u + η * (θ - D.lo) := min_le_left _ _
          dsimp only [U, formula2With_p1] at hU_le_u
          linarith
        · refine le_csInf ⟨_, ⟨y, ⟨hy_icc.1, le_rfl⟩, rfl⟩⟩ ?_
          rintro _ ⟨t, ht, rfl⟩
          rcases le_or_gt t θ with htθ | hθt
          · have hUt := hle_t θ ⟨hθ.1, hθ.2.le⟩ t ⟨ht.1, htθ⟩
            dsimp only [U, formula2With_p1] at hUt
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
      have hx_le : x ≤ θ + δ := by
        have := (abs_lt.mp hx_ball).2
        linarith
      exact hconst_aff x ⟨hx.2, hx_le⟩
    exact haff_deriv.congr_of_eventuallyEq hev (by simp)
  exact ⟨hlip, hle_Q, hderiv⟩

private lemma continuousOn_of_ICcond_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η)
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

private lemma opt_U_lo_nonneg_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (η α : ℝ)
    (hη : 0 < η) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (n k : ℕ)
    (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    0 ≤ U D.lo := by
  by_contra hlt
  push Not at hlt
  rcases hopt with ⟨⟨hQ_b, hQ_mono, hCIF, hIC⟩, hmax⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, hIC3⟩
  let U' := formula2With_p1 D η Q 0
  have hQ_nn : ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ Q θ := fun θ hθ => (hQ_b θ hθ).1
  have hIC' : ICcond D η Q U' :=
    formula2With_ICcond_p1 D η hη Q hQ_nn hQ_mono 0 le_rfl (hQ_nn D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le))
  have hadm' : Admissible D η n k Q U' := ⟨hQ_b, hQ_mono, hCIF, hIC'⟩
  have hU_le_U' : ∀ θ ∈ Set.Icc D.lo D.hi, U θ ≤ U' θ := by
    intro θ hθ
    simp only [U', formula2With_p1]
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
    simp only [U', formula2With_p1, sub_self, mul_zero, add_zero]
    have hset : ((fun t => Q t + η * (D.lo - t)) '' Set.Icc D.lo D.lo) = {Q D.lo} := by
      ext y; simp [le_antisymm_iff]
    rw [hset, csInf_singleton]
    exact min_eq_left (hQ_nn D.lo (Set.left_mem_Icc.mpr D.lo_lt_hi.le))
  have hU_cont : ContinuousOn U (Set.Icc D.lo D.hi) :=
    continuousOn_of_ICcond_p1 D η hη Q U ⟨hU_lip, hU_le_Q, hIC3⟩
  have hU'_cont : ContinuousOn U' (Set.Icc D.lo D.hi) := continuousOn_of_ICcond_p1 D η hη Q U' hIC'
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
  rcases law_props_p1 D with ⟨hlaw_univ, hcompl, _, hpos_oo⟩
  have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
  have hQ_aesm : AEStronglyMeasurable Q D.law := aesm_of_monotoneOn_p1 D Q hQ_mono
  have hU_aesm : AEStronglyMeasurable U D.law := aesm_of_continuousOn_p1 D U hU_cont
  have hU'_aesm : AEStronglyMeasurable U' D.law := aesm_of_continuousOn_p1 D U' hU'_cont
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
    integrable_of_bound_ae_p1 D Q hQ_aesm 1 zero_le_one fun θ hθ => by
      rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2
  have hU_int : Integrable U D.law :=
    integrable_of_bound_ae_p1 D U hU_aesm _ (by positivity) hU_bd
  have hU'_int : Integrable U' D.law :=
    integrable_of_bound_ae_p1 D U' hU'_aesm 1 zero_le_one hU'_bd
  have hθQ_int : Integrable (fun θ => α * θ * Q θ) D.law := by
    have ha : AEStronglyMeasurable (fun θ => α * θ * Q θ) D.law :=
      ((continuous_const.mul continuous_id).aestronglyMeasurable).mul hQ_aesm
    refine integrable_of_bound_ae_p1 D _ ha (|α| * max |D.lo| |D.hi|) (by positivity) fun θ hθ => ?_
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

private lemma U_affine_of_Ioo_covered_p1 (D : CHMSPricing.SpmMatroid.ValueDist) (η : ℝ) (hη : 0 < η)
    (n k : ℕ) (Q U : ℝ → ℝ)
    (hU_cont : ContinuousOn U (Set.Icc D.lo D.hi))
    (hU_lip : ∀ θ ∈ Set.Icc D.lo D.hi, ∀ θ' ∈ Set.Icc D.lo D.hi, θ ≤ θ' →
      0 ≤ U θ' - U θ ∧ U θ' - U θ ≤ η * (θ' - θ))
    (I : Set (ℝ × ℝ)) (hI_count : I.Countable)
    (hI_sub : ∀ p ∈ I, D.lo ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ D.hi)
    (s y : ℝ) (hs : D.lo ≤ s) (hsy : s < y) (hy : y ≤ D.hi)
    (hcov : ∀ θ ∈ Set.Ioo s y \ ((Prod.fst '' I) ∪ (Prod.snd '' I)),
      ∃ p ∈ I, θ ∈ Set.Ioo p.1 p.2 ∧ (NoEffort D η n k Q U p.1 p.2 ∨ Efficient D η n k Q U p.1 p.2)) :
    ∀ t ∈ Set.Icc s y, U t = U s + η * (t - s) := by
  let E : Set ℝ := (Prod.fst '' I) ∪ (Prod.snd '' I)
  have hE_count : E.Countable := (hI_count.image _).union (hI_count.image _)
  let g : ℝ → ℝ := fun t => η * t - U t
  have hg_cont : ContinuousOn g (Set.Icc D.lo D.hi) :=
    (continuousOn_const.mul continuousOn_id).sub hU_cont
  have hg_mono : MonotoneOn g (Set.Icc D.lo D.hi) := fun a ha b hb hab => by
    have := (hU_lip a ha b hb hab).2
    dsimp [g]; linarith
  have hg_const_p : ∀ p ∈ I, NoEffort D η n k Q U p.1 p.2 ∨ Efficient D η n k Q U p.1 p.2 →
      ∀ t ∈ Set.Icc p.1 p.2, g t = g p.1 := by
    intro p hp hreg t ht
    obtain ⟨hp1, hp12, hp2⟩ := hI_sub p hp
    have hp_sub : Set.Icc p.1 p.2 ⊆ Set.Icc D.lo D.hi := Set.Icc_subset_Icc hp1 hp2
    refine const_on_Ioo_of_rightDeriv_zero_p1 g p.1 p.2 hp12 (hg_cont.mono hp_sub)
      (hg_mono.mono hp_sub) (fun θ hθ => ?_) t ht p.1 ⟨le_rfl, hp12.le⟩
    have hdU : HasDerivWithinAt U η (Set.Ici θ) θ := by
      rcases hreg with hNE | hEff
      · exact (hNE.1 θ hθ).2
      · exact (hEff θ hθ).2.2
    have hdlin : HasDerivWithinAt (fun x => η * x) η (Set.Ici θ) θ := by
      simpa using ((hasDerivWithinAt_id θ (Set.Ici θ)).const_mul η)
    simpa [g] using hdlin.fun_sub hdU
  have himage_sub : g '' Set.Icc s y ⊆ g '' E ∪ {g s, g y} := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases hts : t = s
    · right; simp [hts]
    · by_cases hty : t = y
      · right; simp [hty]
      · have htoo : t ∈ Set.Ioo s y := ⟨lt_of_le_of_ne ht.1 (Ne.symm hts), lt_of_le_of_ne ht.2 hty⟩
        by_cases htE : t ∈ E
        · left; exact ⟨t, htE, rfl⟩
        · obtain ⟨p, hpI, htp, hreg⟩ := hcov t ⟨htoo, htE⟩
          left
          refine ⟨p.1, Or.inl ⟨p, hpI, rfl⟩, ?_⟩
          exact (hg_const_p p hpI hreg t (Set.Ioo_subset_Icc_self htp)).symm
  have himage_count : (g '' Set.Icc s y).Countable :=
    ((hE_count.image g).union (Set.to_countable {g s, g y})).mono himage_sub
  have hgs_eq : g s = g y := by
    have hs_icc : s ∈ Set.Icc D.lo D.hi := ⟨hs, hsy.le.trans hy⟩
    have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨hs.trans hsy.le, hy⟩
    have hle : g s ≤ g y := hg_mono hs_icc hy_icc hsy.le
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · exfalso
      have hconn : Set.Icc (g s) (g y) ⊆ g '' Set.Icc s y :=
        intermediate_value_Icc hsy.le (hg_cont.mono (Set.Icc_subset_Icc hs hy))
      have hIoo_count : (Set.Ioo (g s) (g y)).Countable :=
        himage_count.mono (Set.Ioo_subset_Icc_self.trans hconn)
      rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hlt] at hIoo_count
      exact absurd hIoo_count Cardinal.aleph0_lt_continuum.not_ge
  intro t ht
  have hs_icc : s ∈ Set.Icc D.lo D.hi := ⟨hs, hsy.le.trans hy⟩
  have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨hs.trans ht.1, ht.2.trans hy⟩
  have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨hs.trans hsy.le, hy⟩
  have hg_t : g t = g s := le_antisymm
    ((hg_mono ht_icc hy_icc ht.2).trans_eq hgs_eq.symm) (hg_mono hs_icc ht_icc ht.1)
  dsimp [g] at hg_t
  linarith

theorem solution (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (η α : ℝ) (hk : 1 ≤ k) (hkn : k < n) (hη : 0 < η)
    (hconv : ConvexOn ℝ (Set.Icc D.lo D.hi) (QE D n k))
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (Q U : ℝ → ℝ) (hopt : IsOptimal D η α n k Q U) :
    ∃ θ1 θ2 : ℝ, PropOneForm D η n k Q U θ1 θ2 := by
  classical
  obtain ⟨_, hthm⟩ := StratMisrep.theorem_1 D n k η α hk hkn hη hα
  obtain ⟨I, hI_count, hI_sub, hI_disj, hI_reg, hI_cov⟩ := hthm Q U hopt
  rcases hopt.1 with ⟨hQ_b, hQ_mono, hCIF, hIC⟩
  rcases hIC with ⟨hU_lip, hU_le_Q, hIC3⟩
  have hU_cont : ContinuousOn U (Set.Icc D.lo D.hi) :=
    continuousOn_of_ICcond_p1 D η hη Q U ⟨hU_lip, hU_le_Q, hIC3⟩
  have hU_lo_nn : 0 ≤ U D.lo := opt_U_lo_nonneg_p1 D η α hη hα n k Q U hopt
  rcases QE_props_p1 D n k hk hkn with ⟨hQE_cont, hQE_b, hQE_lo, hQE_hi⟩
  let E : Set ℝ := (Prod.fst '' I) ∪ (Prod.snd '' I)
  have hE_count : E.Countable := (hI_count.image _).union (hI_count.image _)
  have hI_mem_prop : ∀ p ∈ I, NoEffort D η n k Q U p.1 p.2 ∨ Efficient D η n k Q U p.1 p.2 ∨
      NoTension D η n k Q U p.1 p.2 := by
    intro p hp
    rcases hI_reg p hp with ⟨h1, _, _⟩ | ⟨_, h2, _⟩ | ⟨_, _, h3⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inl h3)
  -- Helper B: if U θ0 < QE θ0 then U z < QE z for all z ∈ [θ0, D.hi]
  have hU_lt_QE_prop : ∀ θ0 ∈ Set.Icc D.lo D.hi, U θ0 < QE D n k θ0 →
      ∀ z ∈ Set.Icc θ0 D.hi, U z < QE D n k z := by
    intro θ0 hθ0 hlt z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hθ0z
    · exact hlt
    let S_left : Set ℝ := { t ∈ Set.Icc D.lo θ0 | QE D n k t ≤ U t }
    have hS_ne : S_left.Nonempty :=
      ⟨D.lo, ⟨le_rfl, hθ0.1⟩, by linarith⟩
    have hS_bdd : BddAbove S_left := ⟨θ0, fun t ht => ht.1.2⟩
    have hS_closed : IsClosed S_left := by
      have hsub : Set.Icc D.lo θ0 ⊆ Set.Icc D.lo D.hi := Set.Icc_subset_Icc le_rfl hθ0.2
      have hc : ContinuousOn (fun t => QE D n k t - U t) (Set.Icc D.lo θ0) :=
        (hQE_cont.mono hsub).sub (hU_cont.mono hsub)
      have hpre : S_left = Set.Icc D.lo θ0 ∩ (fun t => QE D n k t - U t) ⁻¹' Set.Iic 0 := by
        ext t; simp [S_left]
      rw [hpre]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let s := sSup S_left
    have hs_mem : s ∈ S_left := hS_closed.csSup_mem hS_ne hS_bdd
    have hs_lt : s < θ0 := lt_of_le_of_ne hs_mem.1.2 (fun heq => by
      have := hs_mem.2; rw [heq] at this; linarith)
    have hlt_on : ∀ t ∈ Set.Ioo s θ0, U t < QE D n k t := by
      intro t ht
      by_contra hge
      push Not at hge
      have htS : t ∈ S_left := ⟨⟨hs_mem.1.1.trans ht.1.le, ht.2.le⟩, hge⟩
      linarith [le_csSup hS_bdd htS, ht.1]
    have hU_le_s : U s ≤ QE D n k s := by
      have hcont_diff : ContinuousOn (fun t => U t - QE D n k t) (Set.Icc s θ0) :=
        (hU_cont.sub hQE_cont).mono (Set.Icc_subset_Icc hs_mem.1.1 hθ0.2)
      have hmem_cl : s ∈ closure (Set.Ioo s θ0) := by
        rw [closure_Ioo hs_lt.ne]; exact Set.left_mem_Icc.mpr hs_lt.le
      have hsub_cl : Set.Ioo s θ0 ⊆ {t ∈ Set.Icc s θ0 | U t - QE D n k t ≤ 0} := fun t ht =>
        ⟨Set.Ioo_subset_Icc_self ht, sub_nonpos.mpr (hlt_on t ht).le⟩
      have hcl_closed : IsClosed {t ∈ Set.Icc s θ0 | U t - QE D n k t ≤ 0} := by
        have : {t ∈ Set.Icc s θ0 | U t - QE D n k t ≤ 0} =
            Set.Icc s θ0 ∩ (fun t => U t - QE D n k t) ⁻¹' Set.Iic 0 := by ext t; simp
        rw [this]
        exact hcont_diff.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hss := (hcl_closed.closure_subset_iff.mpr hsub_cl) hmem_cl
      exact sub_nonpos.mp hss.2
    have hUs_eq : U s = QE D n k s := le_antisymm hU_le_s hs_mem.2
    have hcov_s : ∀ θ ∈ Set.Ioo s θ0 \ E, ∃ p ∈ I, θ ∈ Set.Ioo p.1 p.2 ∧
        (NoEffort D η n k Q U p.1 p.2 ∨ Efficient D η n k Q U p.1 p.2) := by
      intro θ ⟨hθ_oo, hθE⟩
      have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨hs_mem.1.1.trans hθ_oo.1.le, hθ_oo.2.le.trans hθ0.2⟩
      rcases hI_cov θ hθ_icc with ⟨p, hpI, hθp⟩ | ⟨p, hpI, hpeq⟩ | ⟨_, hUeq, _⟩
      · rcases hI_mem_prop p hpI with hNE | hEff | hNT
        · exact ⟨p, hpI, hθp, Or.inl hNE⟩
        · exact ⟨p, hpI, hθp, Or.inr hEff⟩
        · exfalso
          have := (hNT θ hθp).2.1
          linarith [hlt_on θ hθ_oo]
      · exfalso
        apply hθE
        rcases hpeq with rfl | rfl
        · exact Or.inl ⟨p, hpI, rfl⟩
        · exact Or.inr ⟨p, hpI, rfl⟩
      · exfalso; linarith [hlt_on θ hθ_oo]
    have hU_aff := U_affine_of_Ioo_covered_p1 D η hη n k Q U hU_cont hU_lip I hI_count hI_sub
      s θ0 hs_mem.1.1 hs_lt hθ0.2 hcov_s θ0 ⟨hs_lt.le, le_rfl⟩
    have hslope1 : η < (QE D n k θ0 - QE D n k s) / (θ0 - s) := by
      rw [lt_div_iff₀ (sub_pos.mpr hs_lt)]
      linarith
    have hslope2 : (QE D n k θ0 - QE D n k s) / (θ0 - s) ≤
        (QE D n k z - QE D n k θ0) / (z - θ0) :=
      hconv.slope_mono_adjacent ⟨hs_mem.1.1, hs_mem.1.2.trans hθ0.2⟩
        ⟨hθ0.1.trans hθ0z.le, hz.2⟩ hs_lt hθ0z
    have hη_lt_z : η * (z - θ0) < QE D n k z - QE D n k θ0 := by
      rw [← lt_div_iff₀ (sub_pos.mpr hθ0z)]
      exact hslope1.trans_le hslope2
    have hU_lip_z := (hU_lip θ0 hθ0 z ⟨hθ0.1.trans hθ0z.le, hz.2⟩ hθ0z.le).2
    linarith
  -- Define S_eff, θ_inf, I_NE, θ2, θ_slope, θ1
  let S_eff : Set ℝ := { θ ∈ Set.Icc D.lo D.hi | U θ < QE D n k θ }
  let θ_inf : ℝ := if h : S_eff.Nonempty then sInf S_eff else D.hi
  have hθ_inf_icc : θ_inf ∈ Set.Icc D.lo D.hi := by
    by_cases h : S_eff.Nonempty
    · have hinf_eq : θ_inf = sInf S_eff := dif_pos h
      rw [hinf_eq]
      exact ⟨le_csInf h (fun x hx => hx.1.1),
        (csInf_le ⟨D.lo, fun x hx => hx.1.1⟩ h.some_mem).trans h.some_mem.1.2⟩
    · have hinf_eq : θ_inf = D.hi := dif_neg h
      rw [hinf_eq]
      exact Set.right_mem_Icc.mpr D.lo_lt_hi.le
  have hQE_le_U_le_inf : ∀ θ ∈ Set.Icc D.lo θ_inf, QE D n k θ ≤ U θ := by
    intro θ hθ
    rcases eq_or_lt_of_le hθ.2 with rfl | hlt
    · by_cases hne : S_eff.Nonempty
      · have hinf_eq : θ_inf = sInf S_eff := dif_pos hne
        by_cases hlo : θ_inf = D.lo
        · rw [hlo, hQE_lo]; exact hU_lo_nn
        · have hmem_cl : θ_inf ∈ closure (Set.Ico D.lo θ_inf) := by
            rw [closure_Ico (Ne.symm hlo)]; exact Set.right_mem_Icc.mpr hθ.1
          have hne_lt : ∀ t ∈ Set.Ico D.lo θ_inf, QE D n k t ≤ U t := by
            intro t ht
            by_contra hlt_t
            push Not at hlt_t
            have htS : t ∈ S_eff := ⟨⟨ht.1, ht.2.le.trans hθ_inf_icc.2⟩, hlt_t⟩
            have : θ_inf ≤ t := by
              rw [hinf_eq]
              exact csInf_le ⟨D.lo, fun x hx => hx.1.1⟩ htS
            linarith [ht.2]
          have hsub : Set.Ico D.lo θ_inf ⊆ {t ∈ Set.Icc D.lo θ_inf | QE D n k t - U t ≤ 0} :=
            fun t ht => ⟨Set.Ico_subset_Icc_self ht, sub_nonpos.mpr (hne_lt t ht)⟩
          have hc : ContinuousOn (fun t => QE D n k t - U t) (Set.Icc D.lo θ_inf) :=
            (hQE_cont.sub hU_cont).mono (Set.Icc_subset_Icc le_rfl hθ_inf_icc.2)
          have hcl_c : IsClosed {t ∈ Set.Icc D.lo θ_inf | QE D n k t - U t ≤ 0} := by
            have : {t ∈ Set.Icc D.lo θ_inf | QE D n k t - U t ≤ 0} =
                Set.Icc D.lo θ_inf ∩ (fun t => QE D n k t - U t) ⁻¹' Set.Iic 0 := by ext t; simp
            rw [this]
            exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
          exact sub_nonpos.mp ((hcl_c.closure_subset_iff.mpr hsub) hmem_cl).2
      · have hnot : ∀ t ∈ Set.Icc D.lo D.hi, QE D n k t ≤ U t := by
          intro t ht
          by_contra hlt_t
          push Not at hlt_t
          exact hne ⟨t, ht, hlt_t⟩
        exact hnot θ_inf hθ_inf_icc
    · by_contra hlt_t
      push Not at hlt_t
      have htS : θ ∈ S_eff := ⟨⟨hθ.1, hlt.le.trans hθ_inf_icc.2⟩, hlt_t⟩
      have hne : S_eff.Nonempty := ⟨θ, htS⟩
      have hle_inf : θ_inf ≤ θ := by
        have hinf_eq : θ_inf = sInf S_eff := dif_pos hne
        rw [hinf_eq]
        exact csInf_le ⟨D.lo, fun x hx => hx.1.1⟩ htS
      linarith
  have hU_lt_QE_gt_inf : ∀ θ ∈ Set.Ioo θ_inf D.hi, U θ < QE D n k θ := by
    intro θ hθ
    have hne : S_eff.Nonempty := by
      by_contra hnot
      have hinf_eq : θ_inf = D.hi := dif_neg hnot
      rw [hinf_eq] at hθ
      linarith [hθ.1, hθ.2]
    have hs : ∃ t ∈ S_eff, t < θ := by
      by_contra hnot
      push Not at hnot
      have hle : θ ≤ θ_inf := by
        have hinf_eq : θ_inf = sInf S_eff := dif_pos hne
        rw [hinf_eq]
        exact le_csInf hne hnot
      linarith [hθ.1]
    obtain ⟨t, htS, htθ⟩ := hs
    exact hU_lt_QE_prop t htS.1 htS.2 θ ⟨htθ.le, hθ.2.le⟩
  have hU_eq_QE_inf : U θ_inf = QE D n k θ_inf := by
    have hge := hQE_le_U_le_inf θ_inf ⟨hθ_inf_icc.1, le_rfl⟩
    have hle : U θ_inf ≤ QE D n k θ_inf := by
      by_cases hhi : θ_inf = D.hi
      · rw [hhi, hQE_hi]
        exact (hU_le_Q D.hi (Set.right_mem_Icc.mpr D.lo_lt_hi.le)).trans
          (hQ_b D.hi (Set.right_mem_Icc.mpr D.lo_lt_hi.le)).2
      · have hlt : θ_inf < D.hi := lt_of_le_of_ne hθ_inf_icc.2 hhi
        have hcl : θ_inf ∈ closure (Set.Ioo θ_inf D.hi) := by
          rw [closure_Ioo hlt.ne]; exact Set.left_mem_Icc.mpr hlt.le
        have hsub : Set.Ioo θ_inf D.hi ⊆ {t ∈ Set.Icc θ_inf D.hi | U t - QE D n k t ≤ 0} :=
          fun t ht => ⟨Set.Ioo_subset_Icc_self ht, sub_nonpos.mpr (hU_lt_QE_gt_inf t ht).le⟩
        have hc : ContinuousOn (fun t => U t - QE D n k t) (Set.Icc θ_inf D.hi) :=
          (hU_cont.sub hQE_cont).mono (Set.Icc_subset_Icc hθ_inf_icc.1 le_rfl)
        have hcl_c : IsClosed {t ∈ Set.Icc θ_inf D.hi | U t - QE D n k t ≤ 0} := by
          have : {t ∈ Set.Icc θ_inf D.hi | U t - QE D n k t ≤ 0} =
              Set.Icc θ_inf D.hi ∩ (fun t => U t - QE D n k t) ⁻¹' Set.Iic 0 := by ext t; simp
          rw [this]
          exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
        exact sub_nonpos.mp ((hcl_c.closure_subset_iff.mpr hsub) hcl).2
    exact le_antisymm hle hge
  -- Define I_NE, θ2
  let I_NE : Set (ℝ × ℝ) := { p ∈ I | NoEffort D η n k Q U p.1 p.2 }
  have hI_NE_fst_le : ∀ p ∈ I_NE, p.1 ≤ θ_inf := by
    intro p ⟨hpI, hNE⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨hp1, hp12, hp2⟩ := hI_sub p hpI
    have hlt_oo : ∀ θ ∈ Set.Ioo p.1 p.2, U θ < QE D n k θ := fun θ hθ =>
      hU_lt_QE_gt_inf θ ⟨hgt.trans hθ.1, hθ.2.trans_le hp2⟩
    have hlt_int : ∫ θ in Set.Ioo p.1 p.2, Q θ ∂D.law < ∫ θ in Set.Ioo p.1 p.2, QE D n k θ ∂D.law := by
      rcases law_props_p1 D with ⟨hlaw_univ, _, _, hpos_oo⟩
      have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
      have hQ_int : IntegrableOn Q (Set.Ioo p.1 p.2) D.law :=
        (integrable_of_bound_ae_p1 D Q (aesm_of_monotoneOn_p1 D Q hQ_mono) 1 zero_le_one
          fun θ hθ => by rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2).integrableOn
      have hQE_int : IntegrableOn (QE D n k) (Set.Ioo p.1 p.2) D.law :=
        (integrable_of_bound_ae_p1 D (QE D n k) (aesm_of_continuousOn_p1 D (QE D n k) hQE_cont)
          1 zero_le_one fun θ hθ => by rw [abs_of_nonneg (hQE_b θ hθ).1]; exact (hQE_b θ hθ).2).integrableOn
      have hsub_pos : 0 < ∫ θ in Set.Ioo p.1 p.2, (QE D n k θ - Q θ) ∂D.law := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsub : Set.Ioo p.1 p.2 ⊆ Function.support (fun θ => QE D n k θ - Q θ) ∩ Set.Ioo p.1 p.2 :=
            fun θ hθ => ⟨ne_of_gt (sub_pos.mpr (by rw [(hNE.1 θ hθ).1]; exact hlt_oo θ hθ)), hθ⟩
          exact (hpos_oo p.1 p.2 hp1 hp12 hp2).trans_le (measure_mono hsub)
        · filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
          rw [(hNE.1 θ hθ).1]
          exact sub_nonneg.mpr (hlt_oo θ hθ).le
        · exact hQE_int.sub hQ_int
      rw [integral_sub hQE_int hQ_int] at hsub_pos
      linarith
    linarith [hNE.2]
  let θ2 : ℝ := max θ_inf (sSup ({ D.lo } ∪ (Prod.snd '' I_NE)))
  have hS_snd_bdd : BddAbove ({ D.lo } ∪ (Prod.snd '' I_NE)) := by
    refine ⟨D.hi, ?_⟩
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · exact D.lo_lt_hi.le
    · exact (hI_sub p hp.1).2.2
  have hS_snd_ne : ({ D.lo } ∪ (Prod.snd '' I_NE)).Nonempty := ⟨D.lo, Or.inl rfl⟩
  have hθ2_icc : θ2 ∈ Set.Icc D.lo D.hi := by
    refine ⟨le_max_of_le_left hθ_inf_icc.1, max_le hθ_inf_icc.2 ?_⟩
    exact csSup_le hS_snd_ne (by rintro x (rfl | ⟨p, hp, rfl⟩); exact D.lo_lt_hi.le; exact (hI_sub p hp.1).2.2)
  have hinf_le_θ2 : θ_inf ≤ θ2 := le_max_left _ _
  have hp_snd_le_θ2 : ∀ p ∈ I_NE, p.2 ≤ θ2 := fun p hp =>
    (le_csSup hS_snd_bdd (Or.inr ⟨p, hp, rfl⟩)).trans (le_max_right _ _)
  -- Define θ_slope and θ1
  let S_slope : Set ℝ :=
    { θ ∈ Set.Ioo D.lo θ_inf | ∀ y ∈ Set.Ioc θ θ_inf, η * (y - θ) ≤ QE D n k y - QE D n k θ }
  let θ_slope : ℝ := sInf ({ θ_inf } ∪ S_slope)
  have hS_slope_bdd : BddBelow ({ θ_inf } ∪ S_slope) := by
    refine ⟨D.lo, ?_⟩
    rintro x (rfl | hx)
    · exact hθ_inf_icc.1
    · exact hx.1.1.le
  have hS_slope_ne : ({ θ_inf } ∪ S_slope).Nonempty := ⟨θ_inf, Or.inl rfl⟩
  have hθ_slope_le_inf : θ_slope ≤ θ_inf := csInf_le hS_slope_bdd (Or.inl rfl)
  have hlo_le_θ_slope : D.lo ≤ θ_slope := le_csInf hS_slope_ne (by
    rintro x (rfl | hx); exact hθ_inf_icc.1; exact hx.1.1.le)
  let θ1 : ℝ := sInf ({ θ_slope } ∪ (Prod.fst '' I_NE))
  have hS_fst_bdd : BddBelow ({ θ_slope } ∪ (Prod.fst '' I_NE)) := by
    refine ⟨D.lo, ?_⟩
    rintro x (rfl | ⟨p, hp, rfl⟩)
    · exact hlo_le_θ_slope
    · exact (hI_sub p hp.1).1
  have hS_fst_ne : ({ θ_slope } ∪ (Prod.fst '' I_NE)).Nonempty := ⟨θ_slope, Or.inl rfl⟩
  have hlo_le_θ1 : D.lo ≤ θ1 := le_csInf hS_fst_ne (by
    rintro x (rfl | ⟨p, hp, rfl⟩); exact hlo_le_θ_slope; exact (hI_sub p hp.1).1)
  have hθ1_le_slope : θ1 ≤ θ_slope := csInf_le hS_fst_bdd (Or.inl rfl)
  have hθ1_le_θ2 : θ1 ≤ θ2 := hθ1_le_slope.trans (hθ_slope_le_inf.trans hinf_le_θ2)
  have hp_fst_ge_θ1 : ∀ p ∈ I_NE, θ1 ≤ p.1 := fun p hp =>
    csInf_le hS_fst_bdd (Or.inr ⟨p, hp, rfl⟩)
  -- Helper: check Efficient D η n k Q U θ2 D.hi
  have hEff_region : Efficient D η n k Q U θ2 D.hi := by
    intro θ hθ
    have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨hθ2_icc.1.trans hθ.1.le, hθ.2.le⟩
    have hθ_gt_inf : θ ∈ Set.Ioo θ_inf D.hi := ⟨hinf_le_θ2.trans_lt hθ.1, hθ.2⟩
    have hU_lt : U θ < QE D n k θ := hU_lt_QE_gt_inf θ hθ_gt_inf
    have hQ_out_E : ∀ z ∈ Set.Ioo θ2 D.hi \ E, Q z = QE D n k z := by
      intro z ⟨hz, hzE⟩
      have hz_icc : z ∈ Set.Icc D.lo D.hi := ⟨hθ2_icc.1.trans hz.1.le, hz.2.le⟩
      have hz_lt : U z < QE D n k z := hU_lt_QE_gt_inf z ⟨hinf_le_θ2.trans_lt hz.1, hz.2⟩
      rcases hI_cov z hz_icc with ⟨p, hpI, hzp⟩ | ⟨p, hpI, hpeq⟩ | ⟨_, _, _⟩
      · rcases hI_mem_prop p hpI with hNE | hEff | hNT
        · exfalso; linarith [hp_snd_le_θ2 p ⟨hpI, hNE⟩, hz.1, hzp.2]
        · exact (hEff z hzp).1
        · exfalso; linarith [(hNT z hzp).2.1, hz_lt]
      · exfalso; apply hzE
        rcases hpeq with rfl | rfl
        · exact Or.inl ⟨p, hpI, rfl⟩
        · exact Or.inr ⟨p, hpI, rfl⟩
      · exfalso; linarith [hz_lt]
    have hQ_eq : Q θ = QE D n k θ := by
      have hd_left : ∀ ε > 0, QE D n k θ - ε ≤ Q θ := by
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hQE_cont θ hθ_icc ε hε
        let a := max θ2 (θ - δ / 2)
        have haθ : a < θ := max_lt hθ.1 (by linarith)
        have hex : ∃ z ∈ Set.Ioo a θ, z ∉ E := by
          by_contra hnot; push Not at hnot
          have hc := hE_count.mono hnot
          rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real haθ] at hc
          exact absurd hc Cardinal.aleph0_lt_continuum.not_ge
        obtain ⟨z, hz_oo, hzE⟩ := hex
        have hz_mem : z ∈ Set.Ioo θ2 D.hi \ E :=
          ⟨⟨(le_max_left _ _).trans_lt hz_oo.1, hz_oo.2.trans hθ.2⟩, hzE⟩
        have hz_icc : z ∈ Set.Icc D.lo D.hi := ⟨hθ2_icc.1.trans hz_mem.1.1.le, hz_mem.1.2.le⟩
        have hdist : dist z θ < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hz_oo.2)]
          linarith [hz_oo.1, le_max_right θ2 (θ - δ / 2)]
        have hQE_near := hδ z hz_icc hdist
        rw [Real.dist_eq, abs_lt] at hQE_near
        have hQz := hQ_mono hz_icc hθ_icc hz_oo.2.le
        rw [hQ_out_E z hz_mem] at hQz
        linarith
      have hd_right : ∀ ε > 0, Q θ ≤ QE D n k θ + ε := by
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hQE_cont θ hθ_icc ε hε
        let b := min D.hi (θ + δ / 2)
        have hθb : θ < b := lt_min hθ.2 (by linarith)
        have hex : ∃ z ∈ Set.Ioo θ b, z ∉ E := by
          by_contra hnot; push Not at hnot
          have hc := hE_count.mono hnot
          rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hθb] at hc
          exact absurd hc Cardinal.aleph0_lt_continuum.not_ge
        obtain ⟨z, hz_oo, hzE⟩ := hex
        have hz_mem : z ∈ Set.Ioo θ2 D.hi \ E :=
          ⟨⟨hθ.1.trans hz_oo.1, hz_oo.2.trans_le (min_le_left _ _)⟩, hzE⟩
        have hz_icc : z ∈ Set.Icc D.lo D.hi := ⟨hθ2_icc.1.trans hz_mem.1.1.le, hz_mem.1.2.le⟩
        have hdist : dist z θ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_oo.1)]
          linarith [hz_oo.2, min_le_right D.hi (θ + δ / 2)]
        have hQE_near := hδ z hz_icc hdist
        rw [Real.dist_eq, abs_lt] at hQE_near
        have hQz := hQ_mono hθ_icc hz_icc hz_oo.1.le
        rw [hQ_out_E z hz_mem] at hQz
        linarith
      have h1 : QE D n k θ ≤ Q θ := le_of_forall_pos_le_add (fun ε hε => by linarith [hd_left ε hε])
      have h2 : Q θ ≤ QE D n k θ := le_of_forall_pos_le_add (fun ε hε => hd_right ε hε)
      exact le_antisymm h2 h1
    refine ⟨hQ_eq, hU_lt, hIC3 θ ⟨hθ_icc.1, hθ.2⟩ (by rw [hQ_eq]; exact hU_lt)⟩
  -- Helper: check NoTension D η n k Q U D.lo θ1
  have hNT_region : NoTension D η n k Q U D.lo θ1 := by
    intro θ hθ
    have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨hθ.1.le, hθ.2.le.trans (hθ1_le_θ2.trans hθ2_icc.2)⟩
    have hU_out_E : ∀ z ∈ Set.Ioo D.lo θ1 \ E, Q z = U z ∧ U z = QE D n k z := by
      intro z ⟨hz, hzE⟩
      have hz_icc : z ∈ Set.Icc D.lo D.hi := ⟨hz.1.le, hz.2.le.trans (hθ1_le_θ2.trans hθ2_icc.2)⟩
      rcases hI_cov z hz_icc with ⟨p, hpI, hzp⟩ | ⟨p, hpI, hpeq⟩ | ⟨hQeq, hUeq, _⟩
      · rcases hI_mem_prop p hpI with hNE | hEff | hNT
        · exfalso; linarith [hp_fst_ge_θ1 p ⟨hpI, hNE⟩, hz.2, hzp.1]
        · exfalso
          have hlt := (hEff z hzp).2.1
          have hle := hQE_le_U_le_inf z ⟨hz.1.le, hz.2.le.trans (hθ1_le_slope.trans hθ_slope_le_inf)⟩
          linarith
        · exact ⟨(hNT z hzp).1, (hNT z hzp).2.1⟩
      · exfalso; apply hzE
        rcases hpeq with rfl | rfl
        · exact Or.inl ⟨p, hpI, rfl⟩
        · exact Or.inr ⟨p, hpI, rfl⟩
      · exact ⟨hQeq, hUeq⟩
    have hU_on_Ioo : ∀ z ∈ Set.Ioo D.lo θ1, U z = QE D n k z := by
      intro z hz
      have hz_icc : z ∈ Set.Icc D.lo D.hi := ⟨hz.1.le, hz.2.le.trans (hθ1_le_θ2.trans hθ2_icc.2)⟩
      have h_eq : ∀ ε > 0, |U z - QE D n k z| ≤ ε := by
        intro ε hε
        obtain ⟨δ1, hδ1_pos, hδ1⟩ := Metric.continuousOn_iff.mp hU_cont z hz_icc (ε / 2) (by linarith)
        obtain ⟨δ2, hδ2_pos, hδ2⟩ := Metric.continuousOn_iff.mp hQE_cont z hz_icc (ε / 2) (by linarith)
        let b := min θ1 (z + min δ1 δ2 / 2)
        have hzb : z < b := lt_min hz.2 (by linarith [lt_min hδ1_pos hδ2_pos])
        have hex : ∃ w ∈ Set.Ioo z b, w ∉ E := by
          by_contra hnot; push Not at hnot
          have hc := hE_count.mono hnot
          rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hzb] at hc
          exact absurd hc Cardinal.aleph0_lt_continuum.not_ge
        obtain ⟨w, hw_oo, hwE⟩ := hex
        have hw_mem : w ∈ Set.Ioo D.lo θ1 \ E :=
          ⟨⟨hz.1.trans hw_oo.1, hw_oo.2.trans_le (min_le_left _ _)⟩, hwE⟩
        have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw_mem.1.1.le, hw_mem.1.2.le.trans (hθ1_le_θ2.trans hθ2_icc.2)⟩
        have hdist1 : dist w z < δ1 := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_oo.1)]
          linarith [hw_oo.2, min_le_right θ1 (z + min δ1 δ2 / 2), min_le_left δ1 δ2]
        have hdist2 : dist w z < δ2 := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_oo.1)]
          linarith [hw_oo.2, min_le_right θ1 (z + min δ1 δ2 / 2), min_le_right δ1 δ2]
        have d1 := hδ1 w hw_icc hdist1
        have d2 := hδ2 w hw_icc hdist2
        rw [Real.dist_eq] at d1 d2
        have hUw := (hU_out_E w hw_mem).2
        calc |U z - QE D n k z| = |(U z - U w) + (QE D n k w - QE D n k z)| := by rw [hUw]; ring_nf
          _ ≤ |U z - U w| + |QE D n k w - QE D n k z| := abs_add_le _ _
          _ = |U w - U z| + |QE D n k w - QE D n k z| := by rw [abs_sub_comm (U z) (U w)]
          _ ≤ ε / 2 + ε / 2 := add_le_add d1.le d2.le
          _ = ε := by ring
      have h0 : |U z - QE D n k z| ≤ 0 := le_of_forall_pos_le_add (fun ε hε => by simpa using h_eq ε hε)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h0)
    have hQ_eq_U : Q θ = U θ := by
      have hd_right : ∀ ε > 0, Q θ ≤ U θ + ε := by
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hU_cont θ hθ_icc ε hε
        let b := min θ1 (θ + δ / 2)
        have hθb : θ < b := lt_min hθ.2 (by linarith)
        have hex : ∃ w ∈ Set.Ioo θ b, w ∉ E := by
          by_contra hnot; push Not at hnot
          have hc := hE_count.mono hnot
          rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hθb] at hc
          exact absurd hc Cardinal.aleph0_lt_continuum.not_ge
        obtain ⟨w, hw_oo, hwE⟩ := hex
        have hw_mem : w ∈ Set.Ioo D.lo θ1 \ E :=
          ⟨⟨hθ.1.trans hw_oo.1, hw_oo.2.trans_le (min_le_left _ _)⟩, hwE⟩
        have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hw_mem.1.1.le, hw_mem.1.2.le.trans (hθ1_le_θ2.trans hθ2_icc.2)⟩
        have hdist : dist w θ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_oo.1)]
          linarith [hw_oo.2, min_le_right θ1 (θ + δ / 2)]
        have hU_near := hδ w hw_icc hdist
        rw [Real.dist_eq, abs_lt] at hU_near
        have hQw := hQ_mono hθ_icc hw_icc hw_oo.1.le
        rw [(hU_out_E w hw_mem).1] at hQw
        linarith
      have h1 : Q θ ≤ U θ := le_of_forall_pos_le_add hd_right
      exact le_antisymm h1 (hU_le_Q θ hθ_icc)
    have hmem_int : θ ∈ interior (Set.Icc D.lo D.hi) := by
      rw [interior_Icc]
      exact ⟨hθ.1, hθ.2.trans_le (hθ1_le_θ2.trans hθ2_icc.2)⟩
    have hd_QE : HasDerivWithinAt (QE D n k) (derivWithin (QE D n k) (Set.Ioi θ) θ) (Set.Ici θ) θ :=
      hasDerivWithinAt_Ioi_iff_Ici.mp (hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hmem_int)
    have hev_U_QE : U =ᶠ[nhdsWithin θ (Set.Ici θ)] QE D n k := by
      rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
      refine ⟨θ1 - θ, sub_pos.mpr hθ.2, fun x hx => ?_⟩
      have hx_lt : x < θ1 := by
        have hx_ball : |x - θ| < θ1 - θ := by simpa [Real.dist_eq] using hx.1
        have := (abs_lt.mp hx_ball).2
        linarith
      exact hU_on_Ioo x ⟨hθ.1.trans_le hx.2, hx_lt⟩
    have hd_U : HasDerivWithinAt U (derivWithin (QE D n k) (Set.Ioi θ) θ) (Set.Ici θ) θ :=
      hd_QE.congr_of_eventuallyEq hev_U_QE (hU_on_Ioo θ hθ)
    have hd_lt_η : derivWithin (QE D n k) (Set.Ioi θ) θ < η := by
      have hnot_mem : θ ∉ S_slope := fun hmem =>
        absurd (csInf_le hS_slope_bdd (Or.inr hmem)) (not_le.mpr (hθ.2.trans_le hθ1_le_slope))
      have hθ_in_inf : θ ∈ Set.Ioo D.lo θ_inf := ⟨hθ.1, hθ.2.trans_le (hθ1_le_slope.trans hθ_slope_le_inf)⟩
      simp only [S_slope, Set.mem_setOf_eq, hθ_in_inf, true_and, not_forall, not_le] at hnot_mem
      obtain ⟨y, hy_ioc, hy_lt⟩ := hnot_mem
      have hy_icc : y ∈ Set.Icc D.lo D.hi := ⟨hθ.1.le.trans hy_ioc.1.le, hy_ioc.2.trans hθ_inf_icc.2⟩
      rw [hconv.rightDeriv_eq_sInf_slope_of_mem_interior hmem_int]
      have hle_slope : sInf (slope (QE D n k) θ '' {w | w ∈ Set.Icc D.lo D.hi ∧ θ < w}) ≤
          slope (QE D n k) θ y := by
        refine csInf_le ?_ ⟨y, ⟨hy_icc, hy_ioc.1⟩, rfl⟩
        exact bddBelow_slope_lt_of_mem_interior hconv hmem_int
      have hslope_lt : slope (QE D n k) θ y < η := by
        rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hy_ioc.1)]
        exact hy_lt
      exact hle_slope.trans_lt hslope_lt
    exact ⟨hQ_eq_U, hU_on_Ioo θ hθ, _, hd_lt_η, hd_U⟩
  -- Helper: check NoEffort D η n k Q U θ1 θ2
  have hNE_region : NoEffort D η n k Q U θ1 θ2 := by
    by_cases h12 : θ1 = θ2
    · rw [h12]
      refine ⟨fun θ hθ => ?_, by simp⟩
      simp only [Set.mem_Ioo] at hθ
      linarith
    have hθ1_lt_θ2 : θ1 < θ2 := lt_of_le_of_ne hθ1_le_θ2 h12
    let g : ℝ → ℝ := fun t => η * t - U t
    have hg_cont : ContinuousOn g (Set.Icc D.lo D.hi) :=
      (continuousOn_const.mul continuousOn_id).sub hU_cont
    have hg_mono : MonotoneOn g (Set.Icc D.lo D.hi) := fun a ha b hb hab => by
      have := (hU_lip a ha b hb hab).2
      dsimp [g]; linarith
    have hno_Eff_in_12 : ∀ p ∈ I, Efficient D η n k Q U p.1 p.2 →
        Disjoint (Set.Ioo p.1 p.2) (Set.Ioo θ1 θ2) := by
      intro p hpI hEff
      rw [Set.disjoint_iff_forall_ne]
      rintro x hx _ hx2 rfl
      have hlt := (hEff x hx).2.1
      rcases le_or_gt x θ_inf with hxinf | hinfx
      · have := hQE_le_U_le_inf x ⟨(hI_sub p hpI).1.trans hx.1.le, hxinf⟩
        linarith
      · have hgt_inf : θ_inf < θ2 := hinfx.trans hx2.2
        have hlt_sup : θ_inf < sSup ({ D.lo } ∪ (Prod.snd '' I_NE)) := by
          by_contra hle; push Not at hle
          have : θ2 = θ_inf := max_eq_left hle
          linarith
        have hsup_eq : θ2 = sSup ({ D.lo } ∪ (Prod.snd '' I_NE)) := max_eq_right hlt_sup.le
        have hex_p' : ∃ p' ∈ I_NE, x < p'.2 := by
          by_contra hnot; push Not at hnot
          have hle : θ2 ≤ x := by
            rw [hsup_eq]
            refine csSup_le hS_snd_ne ?_
            rintro w (rfl | ⟨p', hp', rfl⟩)
            · exact hlo_le_θ1.trans hx2.1.le
            · exact hnot p' hp'
          linarith [hx2.2]
        obtain ⟨p', hp', hxp'⟩ := hex_p'
        have hp'1 : p'.1 ≤ θ_inf := hI_NE_fst_le p' hp'
        have hx_in_p' : x ∈ Set.Ioo p'.1 p'.2 := ⟨hp'1.trans_lt hinfx, hxp'⟩
        have hne_pp' : p ≠ p' := fun heq => by
          rw [heq] at hEff
          rcases hI_reg p' hp'.1 with ⟨_, h2, _⟩ | ⟨_, _, h3⟩ | ⟨_, h2, _⟩
          · exact h2 hp'.2
          · exact h3 hEff
          · exact h2 hp'.2
        exact (hI_disj p hpI p' hp'.1 hne_pp').le_bot ⟨hx, hx_in_p'⟩
    have hQE_lt_U_left : ∀ θ ∈ Set.Ioo θ1 θ_slope, QE D n k θ < U θ := by
      intro θ hθ
      have hex_p : ∃ p ∈ I_NE, p.1 < θ := by
        by_contra hnot; push Not at hnot
        have hle : θ ≤ θ1 := le_csInf hS_fst_ne (by
          rintro x (rfl | ⟨p, hp, rfl⟩); exact hθ.2.le; exact hnot p hp)
        linarith [hθ.1]
      obtain ⟨p, hp, hp1θ⟩ := hex_p
      have hp_sub : Set.Icc p.1 p.2 ⊆ Set.Icc D.lo D.hi :=
        Set.Icc_subset_Icc (hI_sub p hp.1).1 (hI_sub p hp.1).2.2
      have hg_p : ∀ t ∈ Set.Icc p.1 p.2, g t = g p.1 := by
        intro t ht
        refine const_on_Ioo_of_rightDeriv_zero_p1 g p.1 p.2 (hI_sub p hp.1).2.1
          (hg_cont.mono hp_sub) (hg_mono.mono hp_sub) (fun x hx => ?_)
          t ht p.1 ⟨le_rfl, (hI_sub p hp.1).2.1.le⟩
        have hdU := (hp.2.1 x hx).2
        have hdlin : HasDerivWithinAt (fun t => η * t) η (Set.Ici x) x := by
          simpa using ((hasDerivWithinAt_id x (Set.Ici x)).const_mul η)
        simpa [g] using hdlin.fun_sub hdU
      have hslope_lt : ∀ t ∈ Set.Ioo p.1 θ_slope, U t - U p.1 = η * (t - p.1) →
          QE D n k t < U t := by
        intro t ht haff
        have ht_in_inf : t ∈ Set.Ioo D.lo θ_inf :=
          ⟨(hI_sub p hp.1).1.trans_lt ht.1, ht.2.trans_le hθ_slope_le_inf⟩
        have hnot_mem : t ∉ S_slope := fun hm =>
          absurd (csInf_le hS_slope_bdd (Or.inr hm)) (not_le.mpr ht.2)
        simp only [S_slope, Set.mem_setOf_eq, ht_in_inf, true_and, not_forall, not_le] at hnot_mem
        obtain ⟨y, hy_ioc, hy_lt⟩ := hnot_mem
        have hslope_12 : (QE D n k t - QE D n k p.1) / (t - p.1) ≤
            (QE D n k y - QE D n k t) / (y - t) :=
          hconv.slope_mono_adjacent ⟨(hI_sub p hp.1).1, (hI_sub p hp.1).2.1.le.trans (hI_sub p hp.1).2.2⟩
            ⟨((hI_sub p hp.1).1.trans ht.1.le).trans hy_ioc.1.le, hy_ioc.2.trans hθ_inf_icc.2⟩
            ht.1 hy_ioc.1
        have hslope_y : (QE D n k y - QE D n k t) / (y - t) < η :=
          (div_lt_iff₀ (sub_pos.mpr hy_ioc.1)).mpr hy_lt
        have hQE_lt_aff : QE D n k t - QE D n k p.1 < η * (t - p.1) := by
          rw [← div_lt_iff₀ (sub_pos.mpr ht.1)]
          exact hslope_12.trans_lt hslope_y
        have hQE_p1 := hQE_le_U_le_inf p.1 ⟨(hI_sub p hp.1).1, hI_NE_fst_le p hp⟩
        linarith
      by_contra hnot; push Not at hnot
      have hθ_eq : U θ = QE D n k θ :=
        le_antisymm hnot (hQE_le_U_le_inf θ ⟨hlo_le_θ1.trans hθ.1.le, hθ.2.le.trans hθ_slope_le_inf⟩)
      rcases le_or_gt θ p.2 with hθp2 | hp2θ
      · have hgt := hg_p θ ⟨hp1θ.le, hθp2⟩
        have hp1_gt := hg_p p.1 ⟨le_rfl, (hI_sub p hp.1).2.1.le⟩
        have haff : U θ - U p.1 = η * (θ - p.1) := by dsimp [g] at hgt hp1_gt; linarith
        linarith [hslope_lt θ ⟨hp1θ, hθ.2⟩ haff]
      · have hp2_gt_QE : QE D n k p.2 < U p.2 := by
          refine hslope_lt p.2 ⟨(hI_sub p hp.1).2.1, hp2θ.trans hθ.2⟩ ?_
          have h1 := hg_p p.2 ⟨(hI_sub p hp.1).2.1.le, le_rfl⟩
          have h2 := hg_p p.1 ⟨le_rfl, (hI_sub p hp.1).2.1.le⟩
          dsimp [g] at h1 h2; linarith
        let S_hit : Set ℝ := { t ∈ Set.Icc p.2 θ | U t = QE D n k t }
        have hS_hit_ne : S_hit.Nonempty := ⟨θ, ⟨hp2θ.le, le_rfl⟩, hθ_eq⟩
        have hS_hit_bdd : BddBelow S_hit := ⟨p.2, fun t ht => ht.1.1⟩
        have hS_hit_closed : IsClosed S_hit := by
          have hsub : Set.Icc p.2 θ ⊆ Set.Icc D.lo D.hi :=
            Set.Icc_subset_Icc ((hI_sub p hp.1).1.trans (hI_sub p hp.1).2.1.le)
              (hθ.2.le.trans (hθ_slope_le_inf.trans hθ_inf_icc.2))
          have hc : ContinuousOn (fun t => U t - QE D n k t) (Set.Icc p.2 θ) :=
            (hU_cont.sub hQE_cont).mono hsub
          have hpre : S_hit = Set.Icc p.2 θ ∩ (fun t => U t - QE D n k t) ⁻¹' {0} := by
            ext t; simp [S_hit, sub_eq_zero]
          rw [hpre]
          exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
        let s0 := sInf S_hit
        have hs0_mem : s0 ∈ S_hit := hS_hit_closed.csInf_mem hS_hit_ne hS_hit_bdd
        have hp2_lt_s0 : p.2 < s0 := lt_of_le_of_ne hs0_mem.1.1 (fun heq => by
          have := hs0_mem.2; rw [← heq] at this; linarith)
        have hQE_lt_on : ∀ t ∈ Set.Ioo p.2 s0, QE D n k t < U t := by
          intro t ht
          have hle := hQE_le_U_le_inf t ⟨(hI_sub p hp.1).1.trans ((hI_sub p hp.1).2.1.le.trans ht.1.le),
            ht.2.le.trans (hs0_mem.1.2.trans (hθ.2.le.trans hθ_slope_le_inf))⟩
          refine lt_of_le_of_ne hle (fun heq => ?_)
          have ht_hit : t ∈ S_hit := ⟨⟨ht.1.le, ht.2.le.trans hs0_mem.1.2⟩, heq.symm⟩
          linarith [csInf_le hS_hit_bdd ht_hit, ht.2]
        have hcov_s0 : ∀ w ∈ Set.Ioo p.2 s0 \ E, ∃ q ∈ I, w ∈ Set.Ioo q.1 q.2 ∧
            (NoEffort D η n k Q U q.1 q.2 ∨ Efficient D η n k Q U q.1 q.2) := by
          intro w ⟨hw_oo, hwE⟩
          have hw_icc : w ∈ Set.Icc D.lo D.hi :=
            ⟨(hI_sub p hp.1).1.trans ((hI_sub p hp.1).2.1.le.trans hw_oo.1.le),
              hw_oo.2.le.trans (hs0_mem.1.2.trans (hθ.2.le.trans (hθ_slope_le_inf.trans hθ_inf_icc.2)))⟩
          rcases hI_cov w hw_icc with ⟨q, hqI, hwq⟩ | ⟨q, hqI, hqeq⟩ | ⟨_, _, _⟩
          · rcases hI_mem_prop q hqI with hNE | hEff | hNT
            · exact ⟨q, hqI, hwq, Or.inl hNE⟩
            · exact ⟨q, hqI, hwq, Or.inr hEff⟩
            · exfalso; linarith [(hNT w hwq).2.1, hQE_lt_on w hw_oo]
          · exfalso; apply hwE
            rcases hqeq with rfl | rfl
            · exact Or.inl ⟨q, hqI, rfl⟩
            · exact Or.inr ⟨q, hqI, rfl⟩
          · exfalso; linarith [hQE_lt_on w hw_oo]
        have haff_s0 := U_affine_of_Ioo_covered_p1 D η hη n k Q U hU_cont hU_lip I hI_count hI_sub
          p.2 s0 ((hI_sub p hp.1).1.trans (hI_sub p hp.1).2.1.le) hp2_lt_s0
          (hs0_mem.1.2.trans (hθ.2.le.trans (hθ_slope_le_inf.trans hθ_inf_icc.2))) hcov_s0 s0
          ⟨hp2_lt_s0.le, le_rfl⟩
        have haff_p : U p.2 - U p.1 = η * (p.2 - p.1) := by
          have h1 := hg_p p.2 ⟨(hI_sub p hp.1).2.1.le, le_rfl⟩
          have h2 := hg_p p.1 ⟨le_rfl, (hI_sub p hp.1).2.1.le⟩
          dsimp [g] at h1 h2; linarith
        have haff_tot : U s0 - U p.1 = η * (s0 - p.1) := by linarith
        have hs0_mem_oo : s0 ∈ Set.Ioo p.1 θ_slope :=
          ⟨(hI_sub p hp.1).2.1.trans hp2_lt_s0, hs0_mem.1.2.trans_lt hθ.2⟩
        linarith [hslope_lt s0 hs0_mem_oo haff_tot, hs0_mem.2]
    have hg_const_12 : ∀ t ∈ Set.Icc θ1 θ2, g t = g θ1 := by
      have hg_seg1 : g θ1 = g (min θ_slope θ2) := by
        rcases eq_or_lt_of_le (le_min hθ1_le_slope hθ1_le_θ2) with heq | hlt
        · rw [heq]
        · have hcov_1 : ∀ w ∈ Set.Ioo θ1 (min θ_slope θ2) \ E, ∃ p ∈ I, w ∈ Set.Ioo p.1 p.2 ∧
              (NoEffort D η n k Q U p.1 p.2 ∨ Efficient D η n k Q U p.1 p.2) := by
            intro w ⟨hw_oo, hwE⟩
            have hw_icc : w ∈ Set.Icc D.lo D.hi :=
              ⟨hlo_le_θ1.trans hw_oo.1.le, hw_oo.2.le.trans ((min_le_right _ _).trans hθ2_icc.2)⟩
            have hlt_QE := hQE_lt_U_left w ⟨hw_oo.1, hw_oo.2.trans_le (min_le_left _ _)⟩
            rcases hI_cov w hw_icc with ⟨p, hpI, hwp⟩ | ⟨p, hpI, hpeq⟩ | ⟨_, _, _⟩
            · rcases hI_mem_prop p hpI with hNE | hEff | hNT
              · exact ⟨p, hpI, hwp, Or.inl hNE⟩
              · exact ⟨p, hpI, hwp, Or.inr hEff⟩
              · exfalso; linarith [(hNT w hwp).2.1, hlt_QE]
            · exfalso; apply hwE
              rcases hpeq with rfl | rfl
              · exact Or.inl ⟨p, hpI, rfl⟩
              · exact Or.inr ⟨p, hpI, rfl⟩
            · exfalso; linarith [hlt_QE]
          have haff := U_affine_of_Ioo_covered_p1 D η hη n k Q U hU_cont hU_lip I hI_count hI_sub
            θ1 (min θ_slope θ2) hlo_le_θ1 hlt ((min_le_right _ _).trans hθ2_icc.2) hcov_1
            (min θ_slope θ2) ⟨hlt.le, le_rfl⟩
          dsimp [g]; linarith
      have hg_seg2 : g θ_slope = g θ_inf := by
        rcases eq_or_lt_of_le hθ_slope_le_inf with heq | hlt
        · rw [heq]
        · have hslope_ge : ∀ y ∈ Set.Icc θ_slope θ_inf,
              η * (y - θ_slope) ≤ QE D n k y - QE D n k θ_slope := by
            intro y hy
            rcases eq_or_lt_of_le hy.1 with rfl | hlt_y
            · simp
            have hle_cont : ∀ ε > 0, η * (y - θ_slope) ≤ QE D n k y - QE D n k θ_slope + ε := by
              intro ε hε
              obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hQE_cont θ_slope
                ⟨hlo_le_θ_slope, hθ_slope_le_inf.trans hθ_inf_icc.2⟩ (ε / 2) (by linarith)
              set r := min δ (ε / (2 * η))
              have hr_pos : 0 < r := lt_min hδ_pos (div_pos hε (by positivity))
              set bound := min y (θ_slope + r)
              have hlt_bound : θ_slope < bound := lt_min hlt_y (by linarith)
              have hex_s : ∃ x ∈ S_slope, x < bound := by
                by_contra hnot; push Not at hnot
                have hle : bound ≤ θ_slope := by
                  refine le_csInf hS_slope_ne ?_
                  rintro x (rfl | hx)
                  · exact (min_le_left _ _).trans hy.2
                  · exact hnot x hx
                linarith
              obtain ⟨x, hxS, hx_lt⟩ := hex_s
              have hy_ioc : y ∈ Set.Ioc x θ_inf := ⟨hx_lt.trans_le (min_le_left _ _), hy.2⟩
              have hxy_ineq := hxS.2 y hy_ioc
              have hx_icc : x ∈ Set.Icc D.lo D.hi := ⟨hxS.1.1.le, hxS.1.2.le.trans hθ_inf_icc.2⟩
              have hx_gt : θ_slope ≤ x := csInf_le hS_slope_bdd (Or.inr hxS)
              have hx_sub_lt : x - θ_slope < r := by
                have := hx_lt.trans_le (min_le_right y (θ_slope + r))
                linarith
              have hdist : dist x θ_slope < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx_gt)]
                exact hx_sub_lt.trans_le (min_le_left _ _)
              have hQE_near := hδ x hx_icc hdist
              rw [Real.dist_eq, abs_lt] at hQE_near
              have hηx : η * (x - θ_slope) ≤ ε / 2 := by
                have h1 : x - θ_slope ≤ ε / (2 * η) := (hx_sub_lt.le).trans (min_le_right _ _)
                calc η * (x - θ_slope) ≤ η * (ε / (2 * η)) := mul_le_mul_of_nonneg_left h1 hη.le
                  _ = ε / 2 := by field_simp
              linarith
            exact le_of_forall_pos_le_add hle_cont
          let S_hit2 : Set ℝ := { t ∈ Set.Icc θ_slope θ_inf | U t = QE D n k t }
          have hS_hit2_ne : S_hit2.Nonempty := ⟨θ_inf, ⟨hθ_slope_le_inf, le_rfl⟩, hU_eq_QE_inf⟩
          have hS_hit2_bdd : BddBelow S_hit2 := ⟨θ_slope, fun t ht => ht.1.1⟩
          have hS_hit2_closed : IsClosed S_hit2 := by
            have hsub : Set.Icc θ_slope θ_inf ⊆ Set.Icc D.lo D.hi :=
              Set.Icc_subset_Icc hlo_le_θ_slope hθ_inf_icc.2
            have hc : ContinuousOn (fun t => U t - QE D n k t) (Set.Icc θ_slope θ_inf) :=
              (hU_cont.sub hQE_cont).mono hsub
            have hpre : S_hit2 = Set.Icc θ_slope θ_inf ∩ (fun t => U t - QE D n k t) ⁻¹' {0} := by
              ext t; simp [S_hit2, sub_eq_zero]
            rw [hpre]
            exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
          let t1 := sInf S_hit2
          have ht1_mem : t1 ∈ S_hit2 := hS_hit2_closed.csInf_mem hS_hit2_ne hS_hit2_bdd
          have hg_part1 : g θ_slope = g t1 := by
            rcases eq_or_lt_of_le ht1_mem.1.1 with heq | hlt1
            · rw [heq]
            · have hQE_lt1 : ∀ w ∈ Set.Ioo θ_slope t1, QE D n k w < U w := by
                intro w hw
                have hle := hQE_le_U_le_inf w ⟨hlo_le_θ_slope.trans hw.1.le, hw.2.le.trans ht1_mem.1.2⟩
                refine lt_of_le_of_ne hle (fun heq => ?_)
                linarith [csInf_le hS_hit2_bdd ⟨⟨hw.1.le, hw.2.le.trans ht1_mem.1.2⟩, heq.symm⟩, hw.2]
              have hcov_2 : ∀ w ∈ Set.Ioo θ_slope t1 \ E, ∃ p ∈ I, w ∈ Set.Ioo p.1 p.2 ∧
                  (NoEffort D η n k Q U p.1 p.2 ∨ Efficient D η n k Q U p.1 p.2) := by
                intro w ⟨hw_oo, hwE⟩
                have hw_icc : w ∈ Set.Icc D.lo D.hi :=
                  ⟨hlo_le_θ_slope.trans hw_oo.1.le, hw_oo.2.le.trans (ht1_mem.1.2.trans hθ_inf_icc.2)⟩
                rcases hI_cov w hw_icc with ⟨p, hpI, hwp⟩ | ⟨p, hpI, hpeq⟩ | ⟨_, _, _⟩
                · rcases hI_mem_prop p hpI with hNE | hEff | hNT
                  · exact ⟨p, hpI, hwp, Or.inl hNE⟩
                  · exact ⟨p, hpI, hwp, Or.inr hEff⟩
                  · exfalso; linarith [(hNT w hwp).2.1, hQE_lt1 w hw_oo]
                · exfalso; apply hwE
                  rcases hpeq with rfl | rfl
                  · exact Or.inl ⟨p, hpI, rfl⟩
                  · exact Or.inr ⟨p, hpI, rfl⟩
                · exfalso; linarith [hQE_lt1 w hw_oo]
              have haff := U_affine_of_Ioo_covered_p1 D η hη n k Q U hU_cont hU_lip I hI_count hI_sub
                θ_slope t1 hlo_le_θ_slope hlt1 (ht1_mem.1.2.trans hθ_inf_icc.2) hcov_2 t1
                ⟨hlt1.le, le_rfl⟩
              dsimp [g]; linarith
          have hg_part2 : g t1 = g θ_inf := by
            rcases eq_or_lt_of_le ht1_mem.1.2 with heq | hlt2
            · rw [heq]
            · have hslope_t1_inf : η * (θ_inf - t1) ≤ QE D n k θ_inf - QE D n k t1 := by
                rcases eq_or_lt_of_le ht1_mem.1.1 with heq | hlt1
                · rw [← heq]; exact hslope_ge θ_inf ⟨hθ_slope_le_inf, le_rfl⟩
                · have h1 := hslope_ge t1 ht1_mem.1
                  have h2 := hconv.slope_mono_adjacent
                    ⟨hlo_le_θ_slope, hθ_slope_le_inf.trans hθ_inf_icc.2⟩ hθ_inf_icc hlt1 hlt2
                  have h3 : η ≤ (QE D n k t1 - QE D n k θ_slope) / (t1 - θ_slope) :=
                    (le_div_iff₀ (sub_pos.mpr hlt1)).mpr h1
                  rw [← le_div_iff₀ (sub_pos.mpr hlt2)]
                  exact h3.trans h2
              have hU_t1_inf : U θ_inf - U t1 ≤ η * (θ_inf - t1) :=
                (hU_lip t1 ⟨hlo_le_θ_slope.trans ht1_mem.1.1, ht1_mem.1.2.trans hθ_inf_icc.2⟩
                  θ_inf hθ_inf_icc hlt2.le).2
              have hle_g : g θ_inf ≤ g t1 := by
                dsimp [g]; linarith [ht1_mem.2, hU_eq_QE_inf]
              have hge_g : g t1 ≤ g θ_inf :=
                hg_mono ⟨hlo_le_θ_slope.trans ht1_mem.1.1, ht1_mem.1.2.trans hθ_inf_icc.2⟩
                  hθ_inf_icc hlt2.le
              exact le_antisymm hge_g hle_g
          exact hg_part1.trans hg_part2
      have hg_seg3 : g θ_inf = g θ2 := by
        rcases eq_or_lt_of_le hinf_le_θ2 with heq | hlt
        · rw [heq]
        · have hlt_sup : θ_inf < sSup ({ D.lo } ∪ (Prod.snd '' I_NE)) := by
            by_contra hle; push Not at hle
            have : θ2 = θ_inf := max_eq_left hle
            linarith
          have hsup_eq : θ2 = sSup ({ D.lo } ∪ (Prod.snd '' I_NE)) := max_eq_right hlt_sup.le
          have hex_p : ∃ p ∈ I_NE, θ_inf < p.2 := by
            by_contra hnot; push Not at hnot
            have hle : θ2 ≤ θ_inf := by
              rw [hsup_eq]
              refine csSup_le hS_snd_ne ?_
              rintro w (rfl | ⟨p, hp, rfl⟩); exact hθ_inf_icc.1; exact hnot p hp
            linarith
          obtain ⟨p, hp, hinf_p2⟩ := hex_p
          have hp_sub : Set.Icc p.1 p.2 ⊆ Set.Icc D.lo D.hi :=
            Set.Icc_subset_Icc (hI_sub p hp.1).1 (hI_sub p hp.1).2.2
          have hg_p : ∀ t ∈ Set.Icc p.1 p.2, g t = g p.1 := by
            intro t ht
            refine const_on_Ioo_of_rightDeriv_zero_p1 g p.1 p.2 (hI_sub p hp.1).2.1
              (hg_cont.mono hp_sub) (hg_mono.mono hp_sub) (fun x hx => ?_)
              t ht p.1 ⟨le_rfl, (hI_sub p hp.1).2.1.le⟩
            have hdU := (hp.2.1 x hx).2
            have hdlin : HasDerivWithinAt (fun t => η * t) η (Set.Ici x) x := by
              simpa using ((hasDerivWithinAt_id x (Set.Ici x)).const_mul η)
            simpa [g] using hdlin.fun_sub hdU
          have hp1_inf : p.1 ≤ θ_inf := hI_NE_fst_le p hp
          have hp2_le2 : p.2 ≤ θ2 := hp_snd_le_θ2 p hp
          have h1 : g θ_inf = g p.1 := hg_p θ_inf ⟨hp1_inf, hinf_p2.le⟩
          have h2 : g p.2 = g p.1 := hg_p p.2 ⟨(hI_sub p hp.1).2.1.le, le_rfl⟩
          have h_inf_p2 : g θ_inf = g p.2 := h1.trans h2.symm
          have hp2_eq2 : p.2 = θ2 := by
            refine le_antisymm hp2_le2 ?_
            rw [hsup_eq]
            refine csSup_le hS_snd_ne ?_
            rintro w (rfl | ⟨p', hp', rfl⟩)
            · exact (hI_sub p hp.1).1.trans (hI_sub p hp.1).2.1.le
            · by_cases heq : p = p'
              · rw [heq]
              · have hdisj := hI_disj p hp.1 p' hp'.1 heq
                rcases le_or_gt p'.2 p.2 with hle | hgt
                · exact hle
                · exfalso
                  have hp'1 : p'.1 < p.2 := (hI_NE_fst_le p' hp').trans_lt hinf_p2
                  have hp1' : p.1 < p'.2 := (hI_NE_fst_le p hp).trans_lt (hinf_p2.trans hgt)
                  have ha0_lt_b0 : max p.1 p'.1 < min p.2 p'.2 :=
                    lt_min (max_lt (hI_sub p hp.1).2.1 hp'1) (max_lt hp1' (hI_sub p' hp'.1).2.1)
                  have hmid_mem : (max p.1 p'.1 + min p.2 p'.2) / 2 ∈ Set.Ioo p.1 p.2 ∩ Set.Ioo p'.1 p'.2 :=
                    ⟨⟨(le_max_left p.1 p'.1).trans_lt (by linarith),
                      (by linarith : (max p.1 p'.1 + min p.2 p'.2) / 2 < min p.2 p'.2).trans_le (min_le_left _ _)⟩,
                     ⟨(le_max_right p.1 p'.1).trans_lt (by linarith),
                      (by linarith : (max p.1 p'.1 + min p.2 p'.2) / 2 < min p.2 p'.2).trans_le (min_le_right _ _)⟩⟩
                  exact hdisj.le_bot hmid_mem
          rw [← hp2_eq2]; exact h_inf_p2
      have hg_end : g θ1 = g θ2 := by
        rcases le_or_gt θ2 θ_slope with h2s | hs2
        · rw [min_eq_right h2s] at hg_seg1; exact hg_seg1
        · rw [min_eq_left hs2.le] at hg_seg1
          exact hg_seg1.trans (hg_seg2.trans hg_seg3)
      intro t ht
      have ht_icc : t ∈ Set.Icc D.lo D.hi := ⟨hlo_le_θ1.trans ht.1, ht.2.trans hθ2_icc.2⟩
      have h1_icc : θ1 ∈ Set.Icc D.lo D.hi := ⟨hlo_le_θ1, hθ1_le_θ2.trans hθ2_icc.2⟩
      exact le_antisymm ((hg_mono ht_icc hθ2_icc ht.2).trans_eq hg_end.symm)
        (hg_mono h1_icc ht_icc ht.1)
    have hU_aff_12 : ∀ t ∈ Set.Icc θ1 θ2, U t = U θ1 + η * (t - θ1) := by
      intro t ht
      have h := hg_const_12 t ht
      dsimp [g] at h
      linarith
    have hpart1 : ∀ θ ∈ Set.Ioo θ1 θ2, Q θ = U θ ∧ HasDerivWithinAt U η (Set.Ici θ) θ := by
      intro θ hθ
      have hθ_icc : θ ∈ Set.Icc D.lo D.hi := ⟨hlo_le_θ1.trans hθ.1.le, hθ.2.le.trans hθ2_icc.2⟩
      have hd_U : HasDerivWithinAt U η (Set.Ici θ) θ := by
        have haff_d : HasDerivWithinAt (fun t => U θ1 + η * (t - θ1)) η (Set.Ici θ) θ := by
          have hid := (hasDerivWithinAt_id θ (Set.Ici θ)).sub_const θ1
          simpa using ((hasDerivWithinAt_const θ (Set.Ici θ) (U θ1)).fun_add (hid.const_mul η))
        have hev : U =ᶠ[nhdsWithin θ (Set.Ici θ)] (fun t => U θ1 + η * (t - θ1)) := by
          rw [Filter.EventuallyEq, Filter.Eventually, Metric.mem_nhdsWithin_iff]
          refine ⟨θ2 - θ, sub_pos.mpr hθ.2, fun x hx => ?_⟩
          have hx_le : x ≤ θ2 := by
            have hx_ball : |x - θ| < θ2 - θ := by simpa [Real.dist_eq] using hx.1
            have := (abs_lt.mp hx_ball).2
            linarith
          exact hU_aff_12 x ⟨hθ.1.le.trans hx.2, hx_le⟩
        exact haff_d.congr_of_eventuallyEq hev (hU_aff_12 θ (Set.Ioo_subset_Icc_self hθ))
      have hQ_out_E : ∀ z ∈ Set.Ioo θ1 θ2 \ E, Q z = U z := by
        intro z ⟨hz, hzE⟩
        have hz_icc : z ∈ Set.Icc D.lo D.hi := ⟨hlo_le_θ1.trans hz.1.le, hz.2.le.trans hθ2_icc.2⟩
        rcases hI_cov z hz_icc with ⟨p, hpI, hzp⟩ | ⟨p, hpI, hpeq⟩ | ⟨hQeq, _⟩
        · rcases hI_mem_prop p hpI with hNE | hEff | hNT
          · exact (hNE.1 z hzp).1
          · exfalso; exact (hno_Eff_in_12 p hpI hEff).le_bot ⟨hzp, hz⟩
          · exact (hNT z hzp).1
        · exfalso; apply hzE
          rcases hpeq with rfl | rfl
          · exact Or.inl ⟨p, hpI, rfl⟩
          · exact Or.inr ⟨p, hpI, rfl⟩
        · exact hQeq
      have hQ_eq_U : Q θ = U θ := by
        have hd_right : ∀ ε > 0, Q θ ≤ U θ + ε := by
          intro ε hε
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hU_cont θ hθ_icc ε hε
          let b := min θ2 (θ + δ / 2)
          have hθb : θ < b := lt_min hθ.2 (by linarith)
          have hex : ∃ w ∈ Set.Ioo θ b, w ∉ E := by
            by_contra hnot; push Not at hnot
            have hc := hE_count.mono hnot
            rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real hθb] at hc
            exact absurd hc Cardinal.aleph0_lt_continuum.not_ge
          obtain ⟨w, hw_oo, hwE⟩ := hex
          have hw_mem : w ∈ Set.Ioo θ1 θ2 \ E :=
            ⟨⟨hθ.1.trans hw_oo.1, hw_oo.2.trans_le (min_le_left _ _)⟩, hwE⟩
          have hw_icc : w ∈ Set.Icc D.lo D.hi := ⟨hlo_le_θ1.trans hw_mem.1.1.le, hw_mem.1.2.le.trans hθ2_icc.2⟩
          have hdist : dist w θ < δ := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hw_oo.1)]
            linarith [hw_oo.2, min_le_right θ2 (θ + δ / 2)]
          have hU_near := hδ w hw_icc hdist
          rw [Real.dist_eq, abs_lt] at hU_near
          have hQw := hQ_mono hθ_icc hw_icc hw_oo.1.le
          rw [hQ_out_E w hw_mem] at hQw
          linarith
        have h1 : Q θ ≤ U θ := le_of_forall_pos_le_add hd_right
        exact le_antisymm h1 (hU_le_Q θ hθ_icc)
      exact ⟨hQ_eq_U, hd_U⟩
    have hpart2 : ∫ θ in Set.Ioo θ1 θ2, Q θ ∂D.law = ∫ θ in Set.Ioo θ1 θ2, QE D n k θ ∂D.law := by
      rcases law_props_p1 D with ⟨hlaw_univ, _, hcount_zero, _⟩
      have : IsProbabilityMeasure D.law := ⟨hlaw_univ⟩
      have : Countable I_NE := hI_count.mono (fun p hp => hp.1)
      let S_rem : Set ℝ := Set.Ioo θ1 θ2 \ (E ∪ ⋃ p : I_NE, Set.Ioo p.1.1 p.1.2)
      let pieces : Option I_NE → Set ℝ
        | none => S_rem
        | some p => Set.Ioo p.1.1 p.1.2
      have h_sub : (⋃ i : Option I_NE, pieces i) ⊆ Set.Ioo θ1 θ2 := by
        refine Set.iUnion_subset ?_
        rintro (⟨⟩ | ⟨p, hp⟩)
        · exact Set.sdiff_subset
        · exact Set.Ioo_subset_Ioo (hp_fst_ge_θ1 p hp) (hp_snd_le_θ2 p hp)
      have h_ae : (⋃ i : Option I_NE, pieces i) =ᵐ[D.law] Set.Ioo θ1 θ2 := by
        rw [MeasureTheory.ae_eq_set]
        constructor
        · rw [Set.sdiff_eq_empty.mpr h_sub, measure_empty]
        · have hdiff_sub : Set.Ioo θ1 θ2 \ (⋃ i : Option I_NE, pieces i) ⊆ E := by
            intro x ⟨hx_oo, hx_not⟩
            by_contra hxE
            by_cases hxU : x ∈ ⋃ p : I_NE, Set.Ioo p.1.1 p.1.2
            · rw [Set.mem_iUnion] at hxU
              obtain ⟨p, hp⟩ := hxU
              exact hx_not (Set.mem_iUnion.mpr ⟨some p, hp⟩)
            · exact hx_not (Set.mem_iUnion.mpr ⟨none, hx_oo, fun h => h.elim hxE hxU⟩)
          exact measure_mono_null hdiff_sub (hcount_zero E hE_count)
      have hmeas : ∀ i : Option I_NE, MeasurableSet (pieces i) := by
        rintro (⟨⟩ | ⟨p, hp⟩)
        · refine measurableSet_Ioo.diff (hE_count.measurableSet.union ?_)
          exact MeasurableSet.iUnion (fun _ => measurableSet_Ioo)
        · exact measurableSet_Ioo
      have hdisj : Pairwise (Function.onFun Disjoint pieces) := by
        rintro (⟨⟩ | ⟨p, hp⟩) (⟨⟩ | ⟨q, hq⟩) hne
        · exact absurd rfl hne
        · dsimp [Function.onFun]
          rw [Set.disjoint_iff_forall_ne]
          rintro x hx _ hxq rfl
          exact hx.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨q, hq⟩, hxq⟩))
        · dsimp [Function.onFun]
          rw [Set.disjoint_iff_forall_ne]
          rintro x hxp _ hx rfl
          exact hx.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hxp⟩))
        · have hne' : p ≠ q := fun heq => hne (by subst heq; rfl)
          exact hI_disj p hp.1 q hq.1 hne'
      have hQ_int : Integrable Q D.law :=
        integrable_of_bound_ae_p1 D Q (aesm_of_monotoneOn_p1 D Q hQ_mono) 1 zero_le_one
          fun θ hθ => by rw [abs_of_nonneg (hQ_b θ hθ).1]; exact (hQ_b θ hθ).2
      have hQE_int : Integrable (QE D n k) D.law :=
        integrable_of_bound_ae_p1 D (QE D n k) (aesm_of_continuousOn_p1 D (QE D n k) hQE_cont)
          1 zero_le_one fun θ hθ => by rw [abs_of_nonneg (hQE_b θ hθ).1]; exact (hQE_b θ hθ).2
      have hterm : ∀ i : Option I_NE,
          ∫ θ in pieces i, Q θ ∂D.law = ∫ θ in pieces i, QE D n k θ ∂D.law := by
        rintro (⟨⟩ | ⟨p, hp⟩)
        · refine setIntegral_congr_fun (hmeas none) fun x hx => ?_
          have hx_icc : x ∈ Set.Icc D.lo D.hi :=
            ⟨hlo_le_θ1.trans hx.1.1.le, hx.1.2.le.trans hθ2_icc.2⟩
          rcases hI_cov x hx_icc with ⟨p, hpI, hxp⟩ | ⟨p, hpI, hpeq⟩ | ⟨hQeq, hUeq, _⟩
          · rcases hI_mem_prop p hpI with hNE | hEff | hNT
            · exfalso; exact hx.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨p, hpI, hNE⟩, hxp⟩))
            · exfalso; exact (hno_Eff_in_12 p hpI hEff).le_bot ⟨hxp, hx.1⟩
            · exact (hNT x hxp).1.trans (hNT x hxp).2.1
          · exfalso; apply hx.2; left
            rcases hpeq with rfl | rfl
            · exact Or.inl ⟨p, hpI, rfl⟩
            · exact Or.inr ⟨p, hpI, rfl⟩
          · exact hQeq.trans hUeq
        · exact hp.2.2
      rw [← setIntegral_congr_set h_ae, integral_iUnion hmeas hdisj hQ_int.integrableOn]
      rw [← setIntegral_congr_set h_ae, integral_iUnion hmeas hdisj hQE_int.integrableOn]
      exact tsum_congr hterm
    exact ⟨hpart1, hpart2⟩
  exact ⟨θ1, θ2, hlo_le_θ1, hθ1_le_θ2, hθ2_icc.2, hNT_region, hNE_region, hEff_region⟩
