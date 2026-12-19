-- Prove2me | solution 1 for PrimeGap186.trial_unrestricted_band_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:49:27.687421+00:00
-- url     : https://prove2.me/submissions/88b38b4f-b9de-420c-b167-21306f63a7bd

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_4c.hex_79.Thm_PrimeGap186_resample_fragment_coordinate
import Theorems.hex_0d.hex_7b.Thm_PrimeGap186_dyadic_poisson_mean_measure
open MeasureTheory Set PrimeGap186
open scoped ENNReal
noncomputable section
namespace Split186
abbrev A := FiniteMeasure ℝ
abbrev W := ℤ → A
def D (i : ℤ) := Ioc ((2:ℝ)^i) ((2:ℝ)^(i+1))
def M (ω : W) := Measure.sum (fun i => (ω i : Measure ℝ))
lemma ev {S : Set ℝ} (hs : MeasurableSet S) (i : ℤ) :
    Measurable (fun ω : W => (ω i : Measure ℝ) S) :=
  (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (measurable_pi_apply i))
lemma total {S : Set ℝ} (hs : MeasurableSet S) :
    Measurable (fun ω : W => M ω S) := by
  simp only [M,Measure.sum_apply_of_countable]
  exact Measurable.ennreal_tsum (fun i => ev hs i)
lemma frag : Measurable finiteFragments := by
  classical
  suffices h : Measurable (fun ω : W => (finiteFragments ω : Measure ℝ)) from
    h.subtype_mk (p := fun m => IsFiniteMeasure m) (h := fun ω => (finiteFragments ω).property)
  apply Measure.measurable_of_measurable_coe
  intro S hs
  have good : MeasurableSet {ω : W | IsFiniteMeasure (M ω)} := by
    simp only [isFiniteMeasure_iff]
    exact measurableSet_lt (total MeasurableSet.univ) measurable_const
  have eq (ω : W) : (finiteFragments ω : Measure ℝ) S =
      if IsFiniteMeasure (M ω) then M ω S else 0 := by
    unfold finiteFragments M
    split <;> simp_all [M]
  simp_rw [eq]
  exact Measurable.ite good (total hs) measurable_const
lemma apart : Pairwise (fun i j => Disjoint (D i) (D j)) := by
  have e (i j : ℤ) (h : i < j) : Disjoint (D i) (D j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (hx.2.trans (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show i + 1 ≤ j by omega)))) hy.1
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · exact e i j h
  · exact (e j i h).symm
def P (ζ : ℝ) (i : ℤ) := finitePoissonLaw (cappedDyadicIntensity ζ i)
instance prob (ζ : ℝ) (i : ℤ) : IsProbabilityMeasure (P ζ i) :=
  (dyadic_poisson_mean_measure ζ i).1
def Q (ζ : ℝ) := Measure.infinitePi (P ζ)
lemma avg (ζ : ℝ) (i : ℤ) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫⁻ ω, (ω i : Measure ℝ) S ∂Q ζ) = volume (S ∩ (D i ∩ Ioc 0 ζ)) := by
  have hm : Measurable (fun a : A => (a : Measure ℝ) S) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  unfold Q
  rw [← lintegral_map hm (measurable_pi_apply i), Measure.infinitePi_map_eval]
  exact (dyadic_poisson_mean_measure ζ i).2 S hs
lemma finite (ζ : ℝ) : ∀ᵐ ω ∂Q ζ, IsFiniteMeasure (M ω) := by
  have h : (∫⁻ ω, M ω univ ∂Q ζ) < ∞ := by
    simp only [M,Measure.sum_apply_of_countable]
    rw [lintegral_tsum (fun i => (ev MeasurableSet.univ i).aemeasurable)]
    simp_rw [avg ζ _ MeasurableSet.univ,univ_inter]
    have dis : Pairwise (fun i j => Disjoint (D i ∩ Ioc 0 ζ) (D j ∩ Ioc 0 ζ)) :=
      fun _ _ h => (apart h).mono inter_subset_left inter_subset_left
    rw [← measure_iUnion dis (fun i => measurableSet_Ioc.inter measurableSet_Ioc)]
    exact lt_of_le_of_lt (measure_mono (iUnion_subset (fun _ => inter_subset_right)))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  filter_upwards [ae_lt_top (total MeasurableSet.univ) h.ne] with ω hω
  exact ⟨hω⟩
def dropAt (j : ℤ) (ω : W) := Function.update ω j (0:A)
def bg (j : ℤ) (ω : W) := finiteFragments (dropAt j ω)
lemma mbg (j : ℤ) : Measurable (bg j) := by
  refine frag.comp (show Measurable (dropAt j) from ?_)
  apply measurable_pi_lambda
  intro i
  by_cases h : i = j
  · subst i; simp [dropAt]
  · simpa [dropAt,Function.update_of_ne h] using (measurable_pi_apply i : Measurable (fun ω : W => ω i))
lemma replace (ω : W) (j : ℤ) (a : A) :
    M (Function.update ω j a) = (a : Measure ℝ) + M (dropAt j ω) := by
  ext S hs
  rw [Measure.add_apply]
  simp only [M,Measure.sum_apply_of_countable]
  rw [ENNReal.tsum_eq_add_tsum_ite j, Function.update_self]
  congr 1
  apply tsum_congr
  intro i
  by_cases h : i = j
  · subst i; simp [dropAt]
  · simp [dropAt,Function.update_of_ne h,h]
lemma rem (ω : W) (j : ℤ) (hω : IsFiniteMeasure (M ω)) :
    IsFiniteMeasure (M (dropAt j ω)) := by
  have hm := replace ω j (ω j)
  rw [Function.update_eq_self] at hm
  constructor
  have h := hω.measure_univ_lt_top
  rw [hm,Measure.add_apply] at h
  exact lt_of_le_of_lt (le_add_self) h
lemma actual (ω : W) (h : IsFiniteMeasure (M ω)) : (finiteFragments ω : Measure ℝ) = M ω := by
  classical
  have he : finiteFragments ω = (⟨M ω,h⟩ : A) := by
    change (if ht : IsFiniteMeasure (M ω) then (⟨M ω,ht⟩ : A) else (0 : A)) = _
    exact dif_pos h
  rw [he]
  rfl
lemma plus (ω : W) (j : ℤ) (a : A) (hω : IsFiniteMeasure (M ω)) :
    finiteFragments (Function.update ω j a) = a + bg j ω := by
  haveI hr := rem ω j hω
  have ht : IsFiniteMeasure (M (Function.update ω j a)) := by rw [replace]; infer_instance
  apply Subtype.ext
  change (finiteFragments (Function.update ω j a) : Measure ℝ) = ((a + finiteFragments (dropAt j ω) : A) : Measure ℝ)
  rw [actual _ ht,replace,FiniteMeasure.toMeasure_add,actual _ hr]
lemma away (ζ : ℝ) (j : ℤ) : ∀ᵐ ω ∂Q ζ, (bg j ω : Measure ℝ) (D j) = 0 := by
  have hall : ∀ᵐ ω ∂Q ζ, ∀ i, (dropAt j ω i : Measure ℝ) (D j) = 0 := by
    apply ae_all_iff.mpr
    intro i
    by_cases h : i = j
    · subst i; simp [dropAt]
    have eq : D j ∩ (D i ∩ Ioc 0 ζ) = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp ((apart (Ne.symm h)).mono_right inter_subset_left)
    have z := avg ζ i (show MeasurableSet (D j) from measurableSet_Ioc)
    rw [eq,measure_empty] at z
    filter_upwards [(lintegral_eq_zero_iff (ev (show MeasurableSet (D j) from measurableSet_Ioc) i)).mp z] with ω hw
    simpa [dropAt,Function.update_of_ne h] using hw
  filter_upwards [hall,finite ζ] with ω h hω
  unfold bg
  rw [actual _ (rem ω j hω)]
  simp [M,Measure.sum_apply_of_countable,h]
end Split186
open Split186
set_option maxHeartbeats 1800000 in
theorem solution : ∀ n : ℕ,
    let lo := (1/2:ℝ)^(n+1)
    let hi := (1/2:ℝ)^n
    ∃ B : Measure (FiniteMeasure ℝ),
      (∀ᵐ (b : FiniteMeasure ℝ) ∂B, (b : Measure ℝ) (Set.Ioc lo hi) = 0) ∧
      ∀ g : FiniteMeasure ℝ → ℝ≥0∞, Measurable g →
        (∫⁻ a, g a ∂trialPhysicalMeasure) = ∫⁻ b, ∫⁻ a, g (a + b)
          ∂finitePoissonLaw (cappedDyadicIntensity (trialLargestCap : ℝ) (-((n:ℤ)+1))) ∂B := by
  intro n lo hi
  let j := -((n:ℤ)+1)
  let ζ := (trialLargestCap:ℝ)
  let c := ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant * ζ)
  have e : Ioc lo hi = D j := by
    have ea : (2:ℝ)^(-((n:ℤ)+1)) = lo := by
      rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, ← inv_pow, ← one_div] <;> rfl
    have eb : (2:ℝ)^(-((n:ℤ)+1)+1) = hi := by
      rw [show -((n:ℤ)+1)+1 = -(n:ℤ) by omega,zpow_neg,zpow_natCast,← inv_pow,← one_div] <;> rfl
    rw [D,show j = -((n:ℤ)+1) from rfl,ea,eb]
  refine ⟨c • (Q ζ).map (bg j),?_,?_⟩
  · rw [e]
    apply Measure.ae_smul_measure
    rw [ae_map_iff (mbg j).aemeasurable]
    · exact away ζ j
    · exact ((Measure.measurable_coe (show MeasurableSet (D j) from measurableSet_Ioc)).comp
        measurable_subtype_coe) (measurableSet_singleton 0)
  · intro g hg
    have ha : Measurable (fun p : A × A => p.2 + p.1) :=
      (show Measurable (fun p : A × A => (p.2 : Measure ℝ) + (p.1 : Measure ℝ)) from
        (measurable_subtype_coe.comp measurable_snd).add (measurable_subtype_coe.comp measurable_fst)).subtype_mk
          (p := fun m => IsFiniteMeasure m) (h := fun p => (p.2+p.1).property)
    have hG : Measurable (fun b : A => ∫⁻ a, g (a+b) ∂P ζ j) :=
      (show Measurable (fun p : A × A => g (p.2+p.1)) from hg.comp ha).lintegral_prod_right'
    change (∫⁻ a, g a ∂c • (Q ζ).map finiteFragments) =
      ∫⁻ b, (∫⁻ a, g (a+b) ∂P ζ j) ∂c • (Q ζ).map (bg j)
    rw [lintegral_smul_measure,lintegral_smul_measure,lintegral_map hg frag,lintegral_map hG (mbg j)]
    congr 1
    unfold Q
    rw [resample_fragment_coordinate (P ζ) j (fun ω => g (finiteFragments ω)) (hg.comp frag)]
    apply lintegral_congr_ae
    filter_upwards [Split186.finite ζ] with ω hω
    exact lintegral_congr_ae (ae_of_all _ fun a => congrArg g (plus ω j a hω))
