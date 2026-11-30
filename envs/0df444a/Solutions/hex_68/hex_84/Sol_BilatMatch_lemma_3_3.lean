-- Prove2me | solution 1 for BilatMatch.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:19:36.505418+00:00
-- url     : https://prove2.me/submissions/fcb4dd52-9e07-4e20-857a-e137d391e99c

import Mathlib
import Definitions.hex_2d.hex_5d.Def_BilatMatch_sellerCost
import Definitions.hex_af.hex_14.Def_BilatMatch_typewise
import Definitions.hex_1d.hex_5c.Def_BilatMatch_priorClasses

section
open MeasureTheory
open scoped ENNReal
namespace BilatMatch

theorem bm_atoms_subset {μ : Measure ℝ} {D : Set ℝ} (hD : μ Dᶜ = 0) :
    atoms μ ⊆ D := by
  intro x hx
  by_contra h
  exact hx.ne' (measure_mono_null (Set.singleton_subset_iff.mpr h) hD)

theorem bm_finite_atoms {μ : Measure ℝ} (hμ : IsFiniteSupport μ) :
    (atoms μ).Finite ∧ (∀ᵐ t ∂μ, t ∈ atoms μ) := by
  classical
  obtain ⟨hprob,s,hs⟩ := hμ
  refine ⟨s.finite_toSet.subset (bm_atoms_subset hs), ?_⟩
  have ha (x : s) : ∀ᵐ t ∂μ, t = x.val → x.val ∈ atoms μ := by
    by_cases h : μ {x.val} = 0
    · have hne : ∀ᵐ t ∂μ, t ≠ x.val := by simpa [ae_iff] using h
      exact hne.mono fun _ ht h' => (ht h').elim
    · exact ae_of_all _ (fun _ _ => pos_of_ne_zero h)
  filter_upwards [mem_ae_iff.mpr hs, ae_all_iff.mpr ha] with t ht hall
  exact hall ⟨t,ht⟩ rfl

theorem bm_not_regular_finite {μ : Measure ℝ} (hμ : IsFiniteSupport μ) {l u : ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw μ l u f) : False := by
  obtain ⟨_,s,hs⟩ := hμ
  obtain ⟨hlu,hf,_,hpos,hμeq⟩ := hr
  rw [hμeq, Measure.add_apply] at hs
  let ν := (volume : Measure ℝ).restrict (Set.Ioo l u)
  have hnull : (ν.withDensity (fun t => ENNReal.ofReal (f t))) (s : Set ℝ)ᶜ = 0 := (add_eq_zero.mp hs).2
  have hsae := (ae_withDensity_iff hf.ennreal_ofReal).mp (mem_ae_iff.mpr hnull)
  have hseq : ν (s : Set ℝ) = 0 := by
    rw [Measure.restrict_apply s.finite_toSet.measurableSet]
    exact measure_mono_null Set.inter_subset_left (s.finite_toSet.countable.measure_zero volume)
  have hns : ∀ᵐ t ∂ν, t ∉ s := by
    exact (show (s : Set ℝ)ᶜ ∈ ae ν from mem_ae_iff.mpr (by simpa using hseq))
  have hv : ν ≠ 0 := by
    dsimp only [ν]
    rw [Ne, Measure.restrict_eq_zero]
    simp [Real.volume_Ioo, hlu]
  have : NeZero ν := ⟨hv⟩
  have hfalse : ∀ᵐ _ ∂ν, False := by
    filter_upwards [hsae,hpos,hns] with t hx hp hn
    exact hn (hx (ENNReal.ofReal_pos.mpr hp).ne')
  exact hfalse.exists.elim fun _ hf => hf

theorem bm_interval_ae {μ : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hr : IsRegularIntervalLaw μ l u f) : ∀ᵐ t ∂μ, t ∈ Set.Icc l u := by
  obtain ⟨hlu,_,_,_,heq⟩ := hr
  rw [heq, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hlu.le]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2.le⟩)

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm35_int_atoms {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (f : ℝ → ℝ) :
    ∫ t, f t ∂μ = ∑ t ∈ D, μ.real {t} * f t := by
  simpa only [Measure.restrict_eq_self_of_ae_mem hfull, smul_eq_mul] using
    (setIntegral_finset (μ := μ) D (IntegrableOn.finset (f := f)))

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm35_cutoff_bounds (F : Measure ℝ) (m c : ℝ) :
    0 ≤ cutoffAlloc F m c ∧ cutoffAlloc F m c ≤ 1 := by
  classical
  unfold cutoffAlloc
  split
  · exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  · split <;> norm_num

private theorem bm35_cdf (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [← Set.Iio_insert,← Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm35_cutoff_antitone (F : Measure ℝ) [IsFiniteMeasure F] (m : ℝ) :
    Antitone (cutoffAlloc F m) := by
  classical
  intro x y hxy
  rcases hxy.eq_or_lt with rfl | hxy
  · exact le_rfl
  have hF : F.real (Iic x) ≤ F.real (Iio y) := measureReal_mono (fun _ hx => lt_of_le_of_lt hx hxy)
  have htest : 0 < cutoffAlloc F m y → F.real (Iio y) < m := by
    unfold cutoffAlloc
    split_ifs with ha hy
    · intro h
      have hh := lt_of_lt_of_le h (min_le_right _ _)
      have hp := lt_of_lt_of_le h (min_le_right _ _)
      have hd : 0 < (F {y}).toReal := ENNReal.toReal_pos ha.ne' (measure_ne_top _ _)
      have hp' := lt_of_le_of_ne (le_max_left 0 _) (ne_of_lt hh)
      have hq : 0 < (m - (F (Iio y)).toReal) / (F {y}).toReal :=
        (lt_max_iff.mp hh).resolve_left (lt_irrefl _)
      exact sub_pos.mp ((div_pos_iff_of_pos_right hd).mp hq)
    · intro _
      exact (measureReal_mono Iio_subset_Iic_self).trans_lt hy
    · simp
  by_cases hpos : 0 < cutoffAlloc F m y
  · have hm : F.real (Iic x) < m := hF.trans_lt (htest hpos)
    have hxone : cutoffAlloc F m x = 1 := by
      unfold cutoffAlloc
      split_ifs with h h'
      · apply min_eq_left
        apply le_trans _ (le_max_right _ _)
        have hp : 0 < (F {x}).toReal := ENNReal.toReal_pos h.ne' (measure_ne_top _ _)
        apply (le_div_iff₀ hp).mpr
        rw [bm35_cdf] at hm
        change (F (Iio x)).toReal + (F {x}).toReal < m at hm
        linarith only [hm]
      · rfl
      · exact False.elim (h' hm)
    rw [hxone]
    exact (bm35_cutoff_bounds _ _ _).2
  · exact (le_of_not_gt hpos).trans (bm35_cutoff_bounds _ _ _).1

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm35_cdf_atom (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [←Set.Iio_insert, ←Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm35_pivot {F : Measure ℝ} (hf : IsFiniteSupport F) {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∃ c ∈ atoms F, F.real (Iio c) ≤ m ∧ m ≤ F.real (Iic c) := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hD : (D : Set ℝ) = atoms F := hs.coe_toFinset
  have hac : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using ha
  have hd : D.Nonempty := hac.exists
  let U := D.max' hd
  have hU : F.real (Iic U) = 1 := by
    rw [←probReal_univ (μ:=F)]
    apply measureReal_congr
    filter_upwards [hac] with t ht
    exact propext ⟨fun _ => trivial,fun _ => D.le_max' _ ht⟩
  let K := D.filter fun c => m ≤ F.real (Iic c)
  have hk : K.Nonempty := ⟨U,Finset.mem_filter.mpr ⟨D.max'_mem _,hU ▸ hm.2⟩⟩
  let c := K.min' hk
  have hc := Finset.mem_filter.mp (K.min'_mem hk)
  refine ⟨c,hD ▸ hc.1,?_,hc.2⟩
  let L := D.filter (· < c)
  by_cases hn : L.Nonempty
  · let d := L.max' hn
    have hd := Finset.mem_filter.mp (L.max'_mem hn)
    have he : F.real (Iio c) = F.real (Iic d) := by
      apply measureReal_congr
      filter_upwards [hac] with t ht
      apply propext
      change t < c ↔ t ≤ d
      exact ⟨fun h => L.le_max' t (Finset.mem_filter.mpr ⟨ht,h⟩),fun h => h.trans_lt hd.2⟩
    rw [he]
    by_contra! h
    exact (not_le_of_gt hd.2) (K.min'_le d (Finset.mem_filter.mpr ⟨hd.1,h.le⟩))
  · suffices he : F.real (Iio c) = 0 by rw [he]; exact hm.1
    rw [←measureReal_empty (μ := F)]
    apply measureReal_congr
    filter_upwards [hac] with t ht
    apply propext
    exact ⟨fun h => (hn ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩).elim,fun h => h.elim⟩

theorem bm35_pivot_rule {F : Measure ℝ} [IsFiniteMeasure F] {m c : ℝ} (hc : c ∈ atoms F)
    (hlo : F.real (Iio c) ≤ m) (hhi : m ≤ F.real (Iic c)) :
    (∀ x ∈ atoms F, x < c → cutoffAlloc F m x = 1) ∧
    cutoffAlloc F m c = (m-F.real (Iio c))/F.real {c} ∧
    (∀ x ∈ atoms F, c < x → cutoffAlloc F m x = 0) := by
  classical
  have hP (x : ℝ) (hx : x ∈ atoms F) : 0 < F.real {x} := ENNReal.toReal_pos hx.ne' (measure_ne_top _ _)
  refine ⟨?_,?_,?_⟩
  · intro x hx hxc
    rw [cutoffAlloc, if_pos (show 0 < F {x} from hx),min_eq_left]
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (hP _ hx)).mpr
    have he : F.real (Iic x) ≤ F.real (Iio c) := measureReal_mono (fun _ hx => hx.trans_lt hxc)
    rw [bm35_cdf_atom] at he
    change _ ≤ m - F.real (Iio x)
    linarith
  · rw [cutoffAlloc,if_pos (show 0<F {c} from hc),max_eq_right, min_eq_right]
    · rfl
    · apply (div_le_iff₀ (hP _ hc)).mpr
      rw [bm35_cdf_atom] at hhi
      change m - F.real (Iio c) ≤ _
      linarith
    · exact div_nonneg (sub_nonneg.mpr hlo) (hP _ hc).le
  · intro x hx hcx
    rw [cutoffAlloc,if_pos (show 0<F {x} from hx),max_eq_left, min_eq_right zero_le_one]
    have he : F.real (Iic c) ≤ F.real (Iio x) := measureReal_mono (fun _ hc => hc.trans_lt hcx)
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hhi.trans he)) (hP _ hx).le

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm33_left {μ : Measure ℝ} [IsFiniteMeasure μ] {D : Finset ℝ}
    (hfull : ∀ᵐ t ∂μ, t ∈ D) (x : ℝ) :
    μ.real (Iio x) = ∑ y ∈ D, if y < x then μ.real {y} else 0 := by
  classical
  let P := D.filter (· < x)
  have he : Iio x =ᵐ[μ] (P : Set ℝ) := by
    filter_upwards [hfull] with t ht
    apply propext
    change t < x ↔ t ∈ D.filter (· < x)
    simp [ht]
  rw [measureReal_congr he, ← sum_measureReal_singleton]
  simp [P, Finset.sum_filter]

theorem bm33_finite_alloc {F : Measure ℝ} (hf : IsFiniteSupport F) {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∫ x, cutoffAlloc F m x ∂F = m := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  let D := hs.toFinset
  have hd : (D : Set ℝ) = atoms F := hs.coe_toFinset
  have hfull : ∀ᵐ t ∂F, t ∈ D := by simpa [D] using ha
  obtain ⟨c,hc,hlo,hhi⟩ := bm35_pivot hf hm
  obtain ⟨h1,he,h0⟩ := bm35_pivot_rule hc hlo hhi
  have hdc : c ∈ D := by rwa [← hd] at hc
  have hpos : F.real {c} ≠ 0 := (ENNReal.toReal_pos hc.ne' (measure_ne_top _ _)).ne'
  calc
    ∫ x, cutoffAlloc F m x ∂F = ∑ x ∈ D, F.real {x} * cutoffAlloc F m x := bm35_int_atoms hfull _
    _ = ∑ x ∈ D, ((if x < c then F.real {x} else 0) +
        (if x = c then m - F.real (Iio c) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rcases lt_trichotomy x c with h | rfl | h
      · rw [h1 x (hd ▸ hx) h,if_pos h,if_neg h.ne]; ring
      · rw [he,if_neg (lt_irrefl _),if_pos rfl]; field_simp; ring
      · rw [h0 x (hd ▸ hx) h,if_neg h.not_gt,if_neg h.ne']; ring
    _ = m := by rw [Finset.sum_add_distrib,←bm33_left hfull]; simp [hdc]

theorem bm33_finite_integrable {F : Measure ℝ} (hf : IsFiniteSupport F) (f : ℝ → ℝ) : Integrable f F := by
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂F, t ∈ hs.toFinset := by simpa using ha
  have h := IntegrableOn.finset (μ := F) (s := hs.toFinset) (f := f)
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hd] at h

theorem bm33_finite_min {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ)
    (hτ : MonotoneOn τ (atoms F)) {m : ℝ} (hm : m ∈ Icc 0 1)
    (z : ℝ → ℝ) (hz : ∀ c ∈ atoms F, z c ∈ Icc 0 1) (he : ∫ c,z c ∂F = m) :
    sellerCost F τ m ≤ ∫ c, τ c * z c ∂F := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  obtain ⟨c,hc,hlo,hhi⟩ := bm35_pivot hf hm
  obtain ⟨h1,_,h0⟩ := bm35_pivot_rule hc hlo hhi
  have hp : 0 ≤ ∫ x, (τ x - τ c)*(z x-cutoffAlloc F m x) ∂F := by
    apply integral_nonneg_of_ae
    filter_upwards [ha] with x hx
    rcases lt_trichotomy x c with ht | rfl | ht
    · rw [h1 x hx ht]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hτ hx hc ht.le)) (sub_nonpos.mpr (hz x hx).2)
    · simp
    · rw [h0 x hx ht,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (hτ hc hx ht.le)) (hz x hx).1
  have hfun : (fun x => (τ x-τ c)*(z x-cutoffAlloc F m x)) =
    fun x => (τ x*z x - τ x*cutoffAlloc F m x) - τ c*(z x-cutoffAlloc F m x) := by funext x; ring
  rw [hfun,integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _),
    integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _),integral_const_mul,
    integral_sub (bm33_finite_integrable hf _) (bm33_finite_integrable hf _), he, bm33_finite_alloc hf hm,
    sub_self,mul_zero,sub_zero] at hp
  exact sub_nonneg.mp hp

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm33_mass_nested (F : Measure ℝ) {m n : ℝ} (hm : m ≤ n) (c : ℝ) :
    cutoffAlloc F m c ≤ cutoffAlloc F n c := by
  classical
  unfold cutoffAlloc
  split
  · gcongr
  · split_ifs with h h' h' <;> norm_num <;> linarith

theorem bm33_support {F : Measure ℝ} [IsFiniteMeasure F] {D K : Set ℝ} (hK : IsCap D K)
    {m : ℝ} (hm : m ≤ (F K).toReal) {c : ℝ} (hc : c ∈ D) (hcK : c ∉ K) :
    cutoffAlloc F m c = 0 := by
  have hsub : K ⊆ Iio c := fun x hx => lt_of_not_ge (fun h => hcK (hK.2 x hx c hc h))
  have hlo : m ≤ F.real (Iio c) := hm.trans (measureReal_mono hsub)
  change m ≤ (F (Iio c)).toReal at hlo
  unfold cutoffAlloc
  split_ifs with h h'
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlo) ENNReal.toReal_nonneg)]
    exact min_eq_right zero_le_one
  · exact False.elim ((hlo.trans (measureReal_mono Iio_subset_Iic_self)).not_gt h')
  · rfl

theorem bm33_convex {F : Measure ℝ} [IsProbabilityMeasure F] (τ : ℝ → ℝ)
    (hI : ∀ m ∈ Icc 0 1, Integrable (fun c => τ c * cutoffAlloc F m c) F)
    (hA : ∀ m ∈ Icc 0 1, ∫ c,cutoffAlloc F m c ∂F = m)
    (hmin : ∀ m ∈ Icc (0:ℝ) 1, ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Icc (0:ℝ) 1) →
       ∫ c,z c ∂F = m → sellerCost F τ m ≤ ∫ c,τ c*z c ∂F) :
    ConvexOn ℝ (Icc 0 1) (sellerCost F τ) := by
  classical
  have hC : Convex ℝ (Icc (0:ℝ) 1) := convex_Icc _ _
  refine ⟨hC,fun x hx y hy a b ha hb hab => ?_⟩
  let Z := cutoffAlloc F
  have hM (m) : Measurable (Z m) := (bm35_cutoff_antitone F m).measurable
  have hZ (m) : Integrable (Z m) F := by
    apply (integrable_const (1:ℝ)).mono' (hM m).aestronglyMeasurable
    exact ae_of_all _ fun c => (abs_le.mpr ⟨by linarith [(bm35_cutoff_bounds F m c).1],(bm35_cutoff_bounds F m c).2⟩)
  let z := fun c => a*Z x c + b*Z y c
  have hz : Measurable z := (measurable_const.mul (hM x)).add (measurable_const.mul (hM y))
  have hzb (c) : z c ∈ Icc 0 1 := by
    exact hC (bm35_cutoff_bounds F x c) (bm35_cutoff_bounds F y c) ha hb hab
  have he : ∫ c,z c ∂F = a*x + b*y := by
    dsimp [z]
    rw [integral_add ((hZ x).const_mul _) ((hZ y).const_mul _),integral_const_mul,integral_const_mul,hA x hx,hA y hy]
  have H := hmin _ (hC hx hy ha hb hab) z hz hzb he
  have hfun : (fun c => τ c*z c) = fun c => a*(τ c*Z x c)+b*(τ c*Z y c) := by funext c; dsimp [z]; ring
  rw [hfun,integral_add ((hI x hx).const_mul _) ((hI y hy).const_mul _),integral_const_mul,integral_const_mul] at H
  exact H

theorem bm33_finite_continuous {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ) :
    Continuous (sellerCost F τ) := by
  classical
  have : IsProbabilityMeasure F := hf.1
  obtain ⟨hs,ha⟩ := bm_finite_atoms hf
  have hd : ∀ᵐ t ∂F, t ∈ hs.toFinset := by simpa using ha
  have he : sellerCost F τ = fun m => ∑ c ∈ hs.toFinset,F.real {c}*(τ c*cutoffAlloc F m c) :=
    funext fun m => bm35_int_atoms hd _
  rw [he]
  apply continuous_finsetSum
  intro c hc
  have hp : 0 < F {c} := show c ∈ atoms F from hs.mem_toFinset.mp hc
  simp only [cutoffAlloc,if_pos hp]
  fun_prop

theorem bm33_finite_regular {F : Measure ℝ} (hf : IsFiniteSupport F) (τ : ℝ → ℝ)
    (hτ : MonotoneOn τ (atoms F)) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τ c * cutoffAlloc F m c) F ∧
      (∀ c ∈ atoms F, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τ m ≤ ∫ c, τ c*z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ atoms F, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τ) (Set.Icc 0 1) ∧ ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τ) ∧
    (∀ κ : Set ℝ, IsCap (atoms F) κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ atoms F, c ∉ κ → cutoffAlloc F m c = 0) := by
  have : IsProbabilityMeasure F := hf.1
  have hi (m : ℝ) := bm33_finite_integrable hf (fun c => τ c*cutoffAlloc F m c)
  have hmin (m) (hm : m ∈ Icc (0:ℝ) 1) (z : ℝ → ℝ) (_ : Measurable z) (hb : ∀ c, z c ∈ Icc 0 1) :=
    bm33_finite_min hf τ hτ hm z (fun c _ => hb c)
  exact ⟨fun m hm => ⟨hi m,fun c _ => bm35_cutoff_bounds F m c,bm33_finite_alloc hf hm,hmin m hm⟩,
    fun _ _ _ h _ c _ => bm33_mass_nested F h c,(bm33_finite_continuous hf τ).continuousOn,
    bm33_convex τ (fun m _ => hi m) (fun _ hm => bm33_finite_alloc hf hm) hmin,
    fun _ hK _ hm _ hc hout => bm33_support hK hm.2 hc hout⟩

end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch
theorem bm33_finite (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) (hf : IsFiniteSupport F) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τα c * cutoffAlloc F m c) F ∧
      (∀ c ∈ DS, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τα m ≤ ∫ c, τα c * z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ DS, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τα) (Set.Icc 0 1) ∧
    ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τα) ∧
    (∀ κ : Set ℝ, IsCap DS κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ DS, c ∉ κ → cutoffAlloc F m c = 0) := by
  obtain ⟨hD,hm⟩ := hF
  rcases hD with ⟨_,rfl,_⟩ | ⟨a,b,f,hreg,_⟩
  · apply bm33_finite_regular hf
    have hall (x : ℝ) (hx : x ∈ atoms F) : 0 < F (Ici x) := lt_of_lt_of_le hx
      (measure_mono (singleton_subset_iff.mpr (Set.mem_Ici.mpr le_rfl)))
    exact fun x hx y hy h => hm ⟨hx,hall x hx⟩ ⟨hy,hall y hy⟩ h
  · exact (bm_not_regular_finite hf hreg).elim
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm38_interval_of_full_closed {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {D : Set ℝ} (hd : IsClosed D) (hfull : F Dᶜ = 0) :
    Icc l u ⊆ D := by
  let ν := (volume : Measure ℝ).restrict (Ioo l u)
  let ρ := fun c => ENNReal.ofReal (f c)
  have hz : (ν.withDensity ρ) Dᶜ = 0 := by
    rw [hF.2.2.2.2, Measure.add_apply] at hfull
    exact (add_eq_zero.mp hfull).2
  have hν := withDensity_absolutelyContinuous' (μ:=ν) hF.2.1.ennreal_ofReal.aemeasurable
    (hF.2.2.2.1.mono (fun _ ht => (ENNReal.ofReal_pos.mpr ht).ne'))
  have hvol : volume (Dᶜ ∩ Ioo l u) = 0 := by
    simpa [ν,Measure.restrict_apply hd.measurableSet.compl] using hν hz
  have hempty := (hd.isOpen_compl.inter isOpen_Ioo).eq_empty_of_measure_zero hvol
  rw [← closure_Ioo hF.1.ne]
  apply hd.closure_subset_iff.mpr
  intro x hx
  by_contra hn
  have := (show x ∈ Dᶜ ∩ Ioo l u from ⟨hn,hx⟩)
  simpa [hempty] using this

theorem bm38_interval_ae_Ico {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) : ∀ᵐ c ∂F, c ∈ Ico l u := by
  rw [hF.2.2.2.2,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure _ _
    simp [hF.1]
  · apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    exact (ae_restrict_mem measurableSet_Ioo).mono (fun _ h => ⟨h.1.le,h.2⟩)

end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace BilatMatch

theorem bm33_nonatom {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {c : ℝ} (hc : c ≠ l) : F {c} = 0 := by
  rw [hF.2.2.2.2,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  change F {l} * (if l ∈ ({c} : Set ℝ) then 1 else 0) + _ = 0
  rw [if_neg (show l ∉ ({c} : Set ℝ) from hc.symm),mul_zero,zero_add]
  apply withDensity_absolutelyContinuous _ _
  exact measure_singleton _

theorem bm33_cont_cdf {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f) :
    ContinuousOn (fun x => F.real (Iic x)) (Icc l u) := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  intro x hx
  let K := Icc l u
  let T (y t : ℝ) := (Iic y).indicator (fun _ : ℝ => (1:ℝ)) t
  have hT (y) : (∫ t,T y t ∂F) = F.real (Iic y) := integral_indicator_one measurableSet_Iic
  change Tendsto (fun y => F.real (Iic y)) (𝓝[K] x) (𝓝 (F.real (Iic x)))
  simp_rw [←hT]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ)) (Filter.Eventually.of_forall
    fun y => (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · refine Filter.Eventually.of_forall fun y => ae_of_all _ fun t => ?_
    by_cases ht : t ≤ y <;> simp [T,ht]
  · have hh : ∀ᵐ t ∂F, t ≠ x ∨ t = l := by
      by_cases hxl : x = l
      · exact ae_of_all _ fun t => by by_cases ht : t = x; exact Or.inr (ht.trans hxl); exact Or.inl ht
      · have hn : ∀ᵐ t ∂F, t ∉ ({x}:Set ℝ) := by
          rw [ae_iff]; simpa only [not_not,setOf_mem_eq] using bm33_nonatom hF hxl
        exact hn.mono (fun _ h => Or.inl h)
    filter_upwards [hh] with t ht
    by_cases htx : t = x
    · subst t
      have hxl := ht.resolve_left (not_ne_iff.mpr rfl)
      subst x
      apply (tendsto_const_nhds (x:=T l l)).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      simp [T,show l ≤ y from hy.1]
    · rcases lt_or_gt_of_ne htx with h | h
      · apply (tendsto_const_nhds (x:=T x t)).congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with y hy
        simp [T,h.le,hy.le]
      · apply (tendsto_const_nhds (x:=T x t)).congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy
        simp [T,h.not_ge,hy.not_ge]

theorem bm33_interval_mass_pos {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) {x y : ℝ} (hl : l ≤ x) (h : x < y) (hu : y ≤ u) :
    0 < F (Ioo x y) := by
  by_contra! hn
  have hz : F ((Ioo x y)ᶜ)ᶜ = 0 := by simpa using (le_antisymm hn bot_le)
  have he := bm38_interval_of_full_closed hF isOpen_Ioo.isClosed_compl hz
  have hmid := he (show (x+y)/2 ∈ Icc l u from ⟨by linarith,by linarith⟩)
  exact hmid ⟨by linarith,by linarith⟩

theorem bm33_cdf_strict {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {x y : ℝ} (hl : l ≤ x) (h : x < y) (hu : y ≤ u) : F.real (Iic x) < F.real (Iio y) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hpos : 0 < F.real (Ioo x y) := ENNReal.toReal_pos (bm33_interval_mass_pos hF hl h hu).ne' (measure_ne_top _ _)
  have he : Iio y = Iic x ∪ Ioo x y := by
    ext t
    change t < y ↔ t ≤ x ∨ (x < t ∧ t < y)
    exact ⟨fun ht => or_iff_not_imp_left.mpr (fun hn => ⟨lt_of_not_ge hn,ht⟩),fun hh => hh.elim (fun h' => h'.trans_lt h) And.right⟩
  have hd : Disjoint (Iic x) (Ioo x y) := Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx
  rw [he,measureReal_union hd measurableSet_Ioo]
  linarith
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

theorem bm33_cdf_atom (F : Measure ℝ) [IsFiniteMeasure F] (c : ℝ) :
    F.real (Iic c) = F.real (Iio c) + F.real {c} := by
  rw [← Set.Iio_insert,← Set.singleton_union,measureReal_union]
  · exact add_comm _ _
  · exact Set.disjoint_singleton_left.mpr (lt_irrefl c)
  · exact measurableSet_Iio

theorem bm33_reg_pivot {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m : ℝ} (hm : m ∈ Icc 0 1) :
    ∃ c ∈ Icc l u, F.real (Iio c) ≤ m ∧ m ≤ F.real (Iic c) ∧ (c = u → m = 1) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hfull := bm_interval_ae hF
  have hL : F.real (Iio l) = 0 := by
    rw [←measureReal_empty (μ:=F)]
    apply measureReal_congr
    filter_upwards [hfull] with x hx
    exact propext ⟨fun h => (hx.1.not_gt h).elim,fun h => h.elim⟩
  have hU : F.real (Iic u) = 1 := by
    rw [←probReal_univ (μ:=F)]
    apply measureReal_congr
    filter_upwards [hfull] with x hx
    exact propext ⟨fun _ => trivial,fun _ => hx.2⟩
  by_cases hmlo : m ≤ F.real (Iic l)
  · exact ⟨l,left_mem_Icc.mpr hF.1.le,hL ▸ hm.1,hmlo,fun h => (hF.1.ne h).elim⟩
  · obtain ⟨c,hc,he⟩ := intermediate_value_Icc hF.1.le (bm33_cont_cdf hF)
        (show m ∈ Icc (F.real (Iic l)) (F.real (Iic u)) from ⟨(lt_of_not_ge hmlo).le,hU ▸ hm.2⟩)
    exact ⟨c,hc,he ▸ measureReal_mono Iio_subset_Iic_self,he.symm.le,fun h => he.symm.trans (h ▸ hU)⟩

theorem bm33_reg_pivot_rule {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m c : ℝ} (hc : c ∈ Icc l u) (hlo : F.real (Iio c) ≤ m) (hhi : m ≤ F.real (Iic c)) :
    (∀ x ∈ Icc l u, x < c → cutoffAlloc F m x = 1) ∧
     F.real (Iio c) + F.real {c} * cutoffAlloc F m c = m ∧
    (∀ x ∈ Icc l u, c < x → cutoffAlloc F m x = 0) := by
  have : IsProbabilityMeasure F := hF.2.2.1
  refine ⟨?_,?_,?_⟩
  · intro x hx h
    have H : F.real (Iic x) < m := (bm33_cdf_strict hF hx.1 h hc.2).trans_le hlo
    unfold cutoffAlloc
    split_ifs with hatom h'
    · apply min_eq_left
      apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ (ENNReal.toReal_pos hatom.ne' (measure_ne_top _ _))).mpr
      rw [bm33_cdf_atom] at H
      change 1 * F.real {x} ≤ m - F.real (Iio x)
      linarith
    · rfl
    · exact (h' H).elim
  · by_cases h : 0 < F {c}
    · rw [(bm35_pivot_rule (show c ∈ atoms F from h) hlo hhi).2.1]
      have hn : F.real {c} ≠ 0 := (ENNReal.toReal_pos h.ne' (measure_ne_top _ _)).ne'
      field_simp [hn]
      <;> ring
    · have hz : F.real {c}=0 := by rw [measureReal_def,nonpos_iff_eq_zero.mp (le_of_not_gt h)]; rfl
      rw [bm33_cdf_atom,hz,add_zero] at hhi
      simp [hz,hlo.antisymm hhi]
  · intro x hx h
    have H : m < F.real (Iio x) := hhi.trans_lt (bm33_cdf_strict hF hc.1 h hx.2)
    unfold cutoffAlloc
    split_ifs with hatom ht
    · have h' : m ≤ (F (Iio x)).toReal := H.le
      rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') ENNReal.toReal_nonneg)]
      exact min_eq_right zero_le_one
    · exact False.elim ((H.le.trans (measureReal_mono Iio_subset_Iic_self)).not_gt ht)
    · rfl

theorem bm33_reg_alloc {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    {m : ℝ} (hm : m ∈ Icc 0 1) : ∫ x,cutoffAlloc F m x ∂F = m := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  obtain ⟨c,hc,hlo,hhi,_⟩ := bm33_reg_pivot hF hm
  obtain ⟨h1,he,h0⟩ := bm33_reg_pivot_rule hF hc hlo hhi
  let L := (Iio c).indicator (fun _ => (1:ℝ))
  let E := ({c}:Set ℝ).indicator (fun _ => cutoffAlloc F m c)
  have hrep : cutoffAlloc F m =ᵐ[F] fun x => L x + E x := by
    filter_upwards [bm_interval_ae hF] with x hx
    rcases lt_trichotomy x c with h | rfl | h
    · simp [h1 x hx h,L,E,h,h.ne]
    · simp [L,E]
    · simp [h0 x hx h,L,E,h.not_gt,h.ne']
  rw [integral_congr_ae hrep, integral_add ((integrable_const (1:ℝ)).indicator measurableSet_Iio)
        ((integrable_const _).indicator (measurableSet_singleton _))]
  rw [integral_indicator_const (1:ℝ) measurableSet_Iio,integral_indicator_const _ (measurableSet_singleton _)]
  simpa [smul_eq_mul] using he
end BilatMatch
end

section
open MeasureTheory Set
open scoped ENNReal

namespace BilatMatch

theorem bm38_virtual_premium {F : Measure ℝ} {l u α : ℝ} {f q : ℝ → ℝ}
    (hF : IsRegularIntervalLaw F l u f) (hq : Measurable q) {K : ℝ} (hb : ∀ c, |q c| ≤ K) :
    let premium := fun c => (intervalAlphaCost α F l f c - (1 + α)*c) * q c
    Integrable premium F ∧
    ∫ c, premium c ∂F = α * ∫ t in Icc l u, (F (Iic t)).toReal * q t := by
  classical
  let : IsProbabilityMeasure F := hF.2.2.1
  let C (t : ℝ) := (F (Iic t)).toReal
  have hC : Monotone C := fun a b h => ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Iic_subset_Iic.mpr h))
  have hC1 (t : ℝ) : C t ≤ 1 := by
    change (F (Iic t)).toReal ≤ 1
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr (prob_le_one)
  let p := fun c => (intervalAlphaCost α F l f c - (1 + α)*c) * q c
  let ν := (volume : Measure ℝ).restrict (Ioo l u)
  let ρ := fun x => ENNReal.ofReal (f x)
  have hρ : Measurable ρ := hF.2.1.ennreal_ofReal
  have hfin : ∀ᵐ t ∂ν, ρ t < ⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  let : IsFiniteMeasure ν := show IsFiniteMeasure (volume.restrict (Ioo l u)) from inferInstance
  have hCint : Integrable (fun t => C t * q t) ν := by
    refine (integrable_const K).mono' (hC.measurable.mul hq).aestronglyMeasurable (ae_of_all _ ?_)
    intro t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ C t from ENNReal.toReal_nonneg)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hC1 t)).trans (hb t)
  have heq : (fun t => (ρ t).toReal • p t) =ᵐ[ν] (fun t => α * (C t * q t)) := by
    filter_upwards [hF.2.2.2.1, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht hti
    dsimp [p,ρ,C]
    rw [ENNReal.toReal_ofReal ht.le,intervalAlphaCost,if_neg (not_le.mpr hti.1)]
    field_simp [ht.ne']
    <;> ring
  have hintD : Integrable p (ν.withDensity ρ) :=
    (integrable_withDensity_iff_integrable_smul₀' hρ.aemeasurable hfin).mpr
      ((hCint.const_mul α).congr heq.symm)
  have hintA : Integrable p (F {l} • Measure.dirac l) :=
    (integrable_dirac (by simp)).smul_measure (measure_ne_top _ _)
  have hFce : F = F {l} • Measure.dirac l + ν.withDensity ρ := hF.2.2.2.2
  change Integrable p F ∧ _
  refine ⟨(hFce.symm ▸ (hintA.add_measure hintD) : Integrable p F), ?_⟩
  change (∫ c, p c ∂F) = _
  calc
    _ = ∫ c, p c ∂(F {l} • Measure.dirac l + ν.withDensity ρ) :=
      congrArg (fun μ : Measure ℝ => ∫ c, p c ∂μ) hFce
    _ = ∫ t, (ρ t).toReal • p t ∂ν := by
      rw [integral_add_measure hintA hintD, integral_smul_measure, integral_dirac,
        integral_withDensity_eq_integral_toReal_smul hρ hfin]
      simp [p,intervalAlphaCost]
    _ = ∫ t, α * (C t * q t) ∂ν := integral_congr_ae heq
    _ = _ := by rw [integral_const_mul]; dsimp only [ν,C]; rw [restrict_Ioo_eq_restrict_Icc]
end BilatMatch
end

section
open MeasureTheory Set Filter
open scoped Topology
namespace BilatMatch

theorem bm33_M_integrable {F : Measure ℝ} [IsFiniteMeasure F] {τ z : ℝ → ℝ} (hτ : Integrable τ F)
    (hz : Measurable z) (hb : ∀ x, z x ∈ Icc 0 1) : Integrable (fun x => τ x * z x) F :=
  hτ.mul_bdd hz.aestronglyMeasurable (c:=1) (ae_of_all _ fun x => (abs_of_nonneg (hb x).1).trans_le (hb x).2)

theorem bm33_reg_tau {F : Measure ℝ} {l u : ℝ} {f : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (α : ℝ) : Integrable (intervalAlphaCost α F l f) F := by
  have : IsProbabilityMeasure F := hF.2.2.1
  have hp := (bm38_virtual_premium (α:=α) (q:=fun _ => (1:ℝ)) hF measurable_const (K:=1) (by simp)).1
  simp only [mul_one] at hp
  have hx : Integrable (fun t : ℝ => t) F := by
    apply (integrable_const (|l|+|u|)).mono' measurable_id.aestronglyMeasurable
    filter_upwards [bm_interval_ae hF] with t ht
    change |t| ≤ |l|+|u|
    exact abs_le.mpr ⟨by linarith [ht.1,neg_abs_le l,abs_nonneg u],by linarith [ht.2, abs_nonneg l,le_abs_self u]⟩
  exact (hp.add (hx.const_mul (1+α))).congr (ae_of_all _ (fun x => by dsimp; ring))

theorem bm33_reg_continuous {F : Measure ℝ} {l u : ℝ} {f τ : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (hτ : Integrable τ F) : Continuous (sellerCost F τ) := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  apply continuous_iff_continuousAt.mpr
  intro m
  have hS (x y : ℝ) (hx : x ∈ Icc l u) (hy : y ∈ Icc l u) (h : x < y) : F.real (Iic x) < F.real (Iic y) :=
    (bm33_cdf_strict hF hx.1 h hy.2).trans_le (measureReal_mono Iio_subset_Iic_self)
  have hAe : ∀ᵐ x ∂F, 0 < F {x} ∨ F.real (Iic x) ≠ m := by
    by_cases hx : ∃ x ∈ Icc l u, F {x}=0 ∧ F.real (Iic x)=m
    · obtain ⟨x,hx,hz,he⟩ := hx
      have hn : ∀ᵐ t ∂F,t ∉ ({x}:Set ℝ) := by rw [ae_iff]; simpa using hz
      filter_upwards [hn,bm_interval_ae hF] with t ht hd
      right
      intro hh
      rcases lt_or_gt_of_ne (show t ≠ x from ht) with h | h
      · exact (hS t x hd hx h).ne (hh.trans he.symm)
      · exact (hS x t hx hd h).ne (he.trans hh.symm)
    · filter_upwards [bm_interval_ae hF] with t ht
      by_cases ha : 0 < F {t}
      · exact Or.inl ha
      · exact Or.inr (fun he => hx ⟨t,ht,le_antisymm (le_of_not_gt ha) bot_le,he⟩)
  change Tendsto (fun y => ∫ x,τ x*cutoffAlloc F y x ∂F) (𝓝 m) (𝓝 (∫ x,τ x*cutoffAlloc F m x ∂F))
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |τ x|) (Eventually.of_forall
    (fun y => (bm33_M_integrable hτ (bm35_cutoff_antitone F y).measurable (bm35_cutoff_bounds F y)).aestronglyMeasurable))
    (Eventually.of_forall fun y => ae_of_all _ fun x => ?_) hτ.abs ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bm35_cutoff_bounds F y x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (bm35_cutoff_bounds F y x).2
  · filter_upwards [hAe] with x hx
    apply tendsto_const_nhds.mul
    rcases hx with h | h
    · simp only [cutoffAlloc,if_pos h]
      exact (show Continuous (fun y : ℝ => min 1 (max 0 ((y-(F (Iio x)).toReal)/(F {x}).toReal))) by fun_prop).continuousAt
    · by_cases ha : 0 < F {x}
      · simp only [cutoffAlloc,if_pos ha]
        exact (show Continuous (fun y : ℝ => min 1 (max 0 ((y-(F (Iio x)).toReal)/(F {x}).toReal))) by fun_prop).continuousAt
      simp only [cutoffAlloc,if_neg ha]
      change (F (Iic x)).toReal ≠ m at h
      rcases lt_or_gt_of_ne h with h | h
      · rw [if_pos h]
        apply tendsto_const_nhds.congr'
        filter_upwards [lt_mem_nhds h] with y hy
        simp [hy]
      · rw [if_neg h.not_gt]
        apply tendsto_const_nhds.congr'
        filter_upwards [gt_mem_nhds h] with y hy
        simp [hy.not_gt]
end BilatMatch
end

section
open MeasureTheory Set
namespace BilatMatch

private theorem bm33_z_int {F : Measure ℝ} [IsProbabilityMeasure F] {z : ℝ → ℝ}
    (hz : Measurable z) (hb : ∀ x, z x ∈ Icc 0 1) : Integrable z F := by
  apply (integrable_const (1:ℝ)).mono' hz.aestronglyMeasurable
  exact ae_of_all _ fun x => (abs_of_nonneg (hb x).1).trans_le (hb x).2

private theorem bm33_eq_one {F : Measure ℝ} [IsProbabilityMeasure F] {z : ℝ → ℝ} (hI : Integrable z F)
    (hb : ∀ x, z x ≤ 1) (hz : ∫ x,z x ∂F = 1) : ∀ᵐ x ∂F, z x = 1 := by
  have hp : (0:ℝ → ℝ) ≤ᵐ[F] fun x => 1-z x := ae_of_all _ fun x => sub_nonneg.mpr (hb x)
  have he : ∫ x,1-z x ∂F = 0 := by rw [integral_sub (integrable_const _) hI,hz]; simp
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hp ((integrable_const _).sub hI)).mp he] with x hx
  change 1-z x=0 at hx
  linarith

theorem bm33_reg_min {F : Measure ℝ} {l u : ℝ} {f τ : ℝ → ℝ} (hF : IsRegularIntervalLaw F l u f)
    (hI : Integrable τ F) (hτ : MonotoneOn τ (Ico l u)) {m : ℝ} (hm : m ∈ Icc 0 1)
    (z : ℝ → ℝ) (hz : Measurable z) (hb : ∀ c, z c ∈ Icc 0 1) (he : ∫ c,z c ∂F = m) :
    sellerCost F τ m ≤ ∫ c, τ c * z c ∂F := by
  classical
  have : IsProbabilityMeasure F := hF.2.2.1
  let Z := cutoffAlloc F m
  have hZ : Measurable Z := (bm35_cutoff_antitone F m).measurable
  have hZI := bm33_z_int (F:=F) hZ (bm35_cutoff_bounds F m)
  have hzi := bm33_z_int (F:=F) hz hb
  have hmass : ∫ x,Z x ∂F = m := bm33_reg_alloc hF hm
  by_cases hm1 : m = 1
  · apply le_of_eq
    apply integral_congr_ae
    filter_upwards [bm33_eq_one hzi (fun x => (hb x).2) (he.trans hm1),
      bm33_eq_one hZI (fun x => (bm35_cutoff_bounds F m x).2) (hmass.trans hm1)] with x hx hZx
    change τ x * Z x = τ x * z x
    rw [hx,hZx]
  obtain ⟨c,hc,hlo,hhi,hcu⟩ := bm33_reg_pivot hF hm
  have hcu' : c ∈ Ico l u := ⟨hc.1, lt_of_le_of_ne hc.2 (fun h => hm1 (hcu h))⟩
  obtain ⟨h1,_,h0⟩ := bm33_reg_pivot_rule hF hc hlo hhi
  have hp : 0 ≤ ∫ x, (τ x-τ c)*(z x-Z x) ∂F := by
    apply integral_nonneg_of_ae
    filter_upwards [bm38_interval_ae_Ico hF] with x hx
    rcases lt_trichotomy x c with h | rfl | h
    · change 0 ≤ (τ x-τ c)*(z x-cutoffAlloc F m x)
      rw [h1 x ⟨hx.1,hx.2.le⟩ h]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hτ hx hcu' h.le)) (sub_nonpos.mpr (hb x).2)
    · simp
    · change 0 ≤ (τ x-τ c)*(z x-cutoffAlloc F m x)
      rw [h0 x ⟨hx.1,hx.2.le⟩ h,sub_zero]
      exact mul_nonneg (sub_nonneg.mpr (hτ hcu' hx h.le)) (hb x).1
  have hfun : (fun x => (τ x-τ c)*(z x-Z x)) =
    fun x => (τ x*z x-τ x*Z x)-τ c*(z x-Z x) := by funext x; ring
  have hi := bm33_M_integrable hI hz hb
  have hZi := bm33_M_integrable hI hZ (bm35_cutoff_bounds F m)
  rw [hfun, integral_sub (f:=fun x => τ x*z x-τ x*Z x) (g:=fun x => τ c*(z x-Z x)) (hi.sub hZi) ((hzi.sub hZI).const_mul _),
    integral_sub hi hZi,integral_const_mul,integral_sub (f:=z) (g:=Z) hzi hZI,hmass,he,sub_self,mul_zero,sub_zero] at hp
  exact sub_nonneg.mp hp

end BilatMatch
end

section
open MeasureTheory Set BilatMatch

theorem solution (α : ℝ) (hα : 0 ≤ α) (F : Measure ℝ) (DS : Set ℝ) (τα : ℝ → ℝ)
    (hF : IsAlphaWeaklyRegular α F DS τα) :
    (∀ m ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun c => τα c * cutoffAlloc F m c) F ∧
      (∀ c ∈ DS, cutoffAlloc F m c ∈ Set.Icc (0 : ℝ) 1) ∧
      ∫ c, cutoffAlloc F m c ∂F = m ∧
      ∀ z : ℝ → ℝ, Measurable z → (∀ c, z c ∈ Set.Icc (0 : ℝ) 1) → ∫ c, z c ∂F = m →
        sellerCost F τα m ≤ ∫ c, τα c * z c ∂F) ∧
    (∀ m m' : ℝ, 0 ≤ m → m ≤ m' → m' ≤ 1 → ∀ c ∈ DS, cutoffAlloc F m c ≤ cutoffAlloc F m' c) ∧
    ContinuousOn (sellerCost F τα) (Set.Icc 0 1) ∧
    ConvexOn ℝ (Set.Icc 0 1) (sellerCost F τα) ∧
    (∀ κ : Set ℝ, IsCap DS κ → ∀ m ∈ Set.Icc (0 : ℝ) (F κ).toReal,
      ∀ c ∈ DS, c ∉ κ → cutoffAlloc F m c = 0) := by
  rcases hF.1 with ⟨hf,hds,ht⟩ | ⟨l,u,f,hr,hds,ht⟩
  · exact bm33_finite α hα F DS τα hF hf
  · subst DS τα
    have : IsProbabilityMeasure F := hr.2.2.1
    let τ := intervalAlphaCost α F l f
    have hi := bm33_reg_tau hr α
    have hm : MonotoneOn τ (Ico l u) := by
      have hall (x : ℝ) (hx : x ∈ Ico l u) : 0 < F (Ici x) := lt_of_lt_of_le
        (bm33_interval_mass_pos hr hx.1 hx.2 (le_rfl : u ≤ u))
        (measure_mono (fun _ hy => hy.1.le))
      intro x hx y hy h
      exact hF.2 ⟨⟨hx.1,hx.2.le⟩,hall x hx⟩ ⟨⟨hy.1,hy.2.le⟩,hall y hy⟩ h
    have hI (m : ℝ) := bm33_M_integrable hi (bm35_cutoff_antitone F m).measurable (bm35_cutoff_bounds F m)
    have hmin (m) (h : m ∈ Icc (0:ℝ) 1) := bm33_reg_min hr hi hm h
    exact ⟨fun m h => ⟨hI m,fun c _ => bm35_cutoff_bounds F m c,bm33_reg_alloc hr h,hmin m h⟩,
      fun _ _ _ h _ c _ => bm33_mass_nested F h c,(bm33_reg_continuous hr hi).continuousOn,
      bm33_convex τ (fun m _ => hI m) (fun _ h => bm33_reg_alloc hr h) hmin,
      fun _ hK _ h _ hc hn => bm33_support hK h.2 hc hn⟩
end
