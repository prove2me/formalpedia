-- Prove2me | solution 1 for UnanimousConsent.theorem_5_b
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:28:13.009886+00:00
-- url     : https://prove2.me/submissions/7612e093-6ada-44c7-b4fa-66a7d68a9b89

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening
import Theorems.hex_2d.hex_83.Thm_ProbabilityMeasureSpace_secondCountableTopology
import Theorems.hex_21.hex_a3.Thm_komlos_L1

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace UnanimousConsent
namespace PostLib

lemma meas_toMeasure : Measurable (fun ψ : Posterior => (ψ : Measure ℝ)) := measurable_subtype_coe

lemma meas_eval {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (fun ψ : Posterior => (ψ : Measure ℝ) B) :=
  (Measure.measurable_coe hB).comp meas_toMeasure

lemma eq_of_Iic_rat {φ ψ : Posterior}
    (h : ∀ q : ℚ, (φ : Measure ℝ) (Iic (q:ℝ)) = (ψ : Measure ℝ) (Iic q)) : φ = ψ := by
  apply Subtype.ext
  change (φ : Measure ℝ) = (ψ : Measure ℝ)
  refine ext_of_generate_finite _ (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat)
    Real.isPiSystem_Iic_rat ?_ (by simp)
  intro s hs
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨q, rfl⟩ := hs
  exact h q

instance : MeasurableSingletonClass Posterior := ⟨fun ψ => by
  have e : ({ψ} : Set Posterior) =
      ⋂ q : ℚ, {φ : Posterior | (φ : Measure ℝ) (Iic (q:ℝ)) = (ψ : Measure ℝ) (Iic q)} := by
    ext φ
    simp only [mem_singleton_iff, mem_iInter, mem_setOf_eq]
    constructor
    · rintro rfl q; rfl
    · exact eq_of_Iic_rat
  rw [e]
  exact MeasurableSet.iInter fun q => meas_eval measurableSet_Iic (measurableSet_singleton _)⟩

lemma intg_bdd (ψ : Posterior) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    Integrable h (ψ : Measure ℝ) :=
  Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hb x)

lemma int_eq_lint (ψ : Posterior) {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ}
    (hb : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂(ψ : Measure ℝ) = (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal :=
  integral_eq_lintegral_pos_part_sub_lintegral_neg_part (intg_bdd ψ hh hb)

lemma meas_int {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    Measurable (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) := by
  have e : (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) = fun (ψ : Posterior) =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal := funext fun ψ => int_eq_lint ψ hh hb
  rw [e]
  refine Measurable.sub ?_ ?_
  · exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh)).comp
      meas_toMeasure).ennreal_toReal
  · exact ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh.neg)).comp
      meas_toMeasure).ennreal_toReal

/-- the pooled (unnormalized) measure of the posteriors in `A`. -/
noncomputable def pool (τ : Measure Posterior) (A : Set Posterior) : Measure ℝ :=
  Measure.join ((τ.restrict A).map (fun ψ : Posterior => (ψ : Measure ℝ)))

lemma pool_apply (τ : Measure Posterior) (A : Set Posterior) {B : Set ℝ} (hB : MeasurableSet B) :
    pool τ A B = ∫⁻ ψ in A, (ψ : Measure ℝ) B ∂τ := by
  rw [pool, Measure.join_apply hB, lintegral_map (Measure.measurable_coe hB) meas_toMeasure]

lemma pool_lint (τ : Measure Posterior) (A : Set Posterior) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(pool τ A) = ∫⁻ ψ in A, ∫⁻ x, f x ∂(ψ : Measure ℝ) ∂τ := by
  rw [pool, Measure.lintegral_join hf.aemeasurable,
    lintegral_map (Measure.measurable_lintegral hf) meas_toMeasure]

lemma pool_univ (τ : Measure Posterior) (A : Set Posterior) : pool τ A univ = τ A := by
  rw [pool_apply τ A MeasurableSet.univ]
  simp

instance (τ : Measure Posterior) [IsFiniteMeasure τ] (A : Set Posterior) :
    IsFiniteMeasure (pool τ A) := ⟨by rw [pool_univ]; exact measure_lt_top _ _⟩

lemma lint_le (ψ : Posterior) {h : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ) ≤ ENNReal.ofReal C := by
  calc ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ) ≤ ∫⁻ _, ENNReal.ofReal C ∂(ψ : Measure ℝ) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hb x))
    _ = ENNReal.ofReal C := by simp

lemma pool_int (τ : Measure Posterior) [IsFiniteMeasure τ] (A : Set Posterior)
    {h : ℝ → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C) :
    ∫ x, h x ∂(pool τ A) = ∫ ψ in A, ∫ x, h x ∂(ψ : Measure ℝ) ∂τ := by
  have hint : Integrable h (pool τ A) :=
    Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  have hbn : ∀ x, |-h x| ≤ C := fun x => by rw [abs_neg]; exact hb x
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    pool_lint τ A (f := fun x => ENNReal.ofReal (h x)) (ENNReal.measurable_ofReal.comp hh),
    pool_lint τ A (f := fun x => ENNReal.ofReal (-h x)) (ENNReal.measurable_ofReal.comp hh.neg)]
  have m1 : Measurable (fun ψ : Posterior => ∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh)).comp meas_toMeasure
  have m2 : Measurable (fun ψ : Posterior => ∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)) :=
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hh.neg)).comp meas_toMeasure
  have i1 : Integrable (fun ψ : Posterior =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal) (τ.restrict A) :=
    Integrable.of_bound m1.ennreal_toReal.aestronglyMeasurable (C ⊔ 0) (ae_of_all _ fun ψ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      calc _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              (lint_le ψ hb)
        _ ≤ C ⊔ 0 := by rw [ENNReal.toReal_ofReal'])
  have i2 : Integrable (fun ψ : Posterior =>
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal) (τ.restrict A) :=
    Integrable.of_bound m2.ennreal_toReal.aestronglyMeasurable (C ⊔ 0) (ae_of_all _ fun ψ => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      calc _ ≤ (ENNReal.ofReal C).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
              (lint_le ψ hbn)
        _ ≤ C ⊔ 0 := by rw [ENNReal.toReal_ofReal'])
  have e : (fun ψ : Posterior => ∫ x, h x ∂(ψ : Measure ℝ)) = fun (ψ : Posterior) =>
      (∫⁻ x, ENNReal.ofReal (h x) ∂(ψ : Measure ℝ)).toReal -
      (∫⁻ x, ENNReal.ofReal (-h x) ∂(ψ : Measure ℝ)).toReal := funext fun ψ => int_eq_lint ψ hh hb
  rw [e, integral_sub i1 i2, integral_toReal m1.aemeasurable, integral_toReal m2.aemeasurable]
  · exact ae_of_all _ fun ψ => (lint_le ψ hbn).trans_lt ENNReal.ofReal_lt_top
  · exact ae_of_all _ fun ψ => (lint_le ψ hb).trans_lt ENNReal.ofReal_lt_top


instance : SecondCountableTopology Posterior :=
  ProbabilityMeasureSpace.secondCountableTopology (X := ℝ)

lemma realizable_ae (τ : Measure Posterior) : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ :=
  Measure.support_mem_ae

lemma pool_le (τ : Measure Posterior) (A : Set Posterior) : pool τ A ≤ pool τ univ := by
  refine Measure.le_iff.mpr fun B hB => ?_
  rw [pool_apply τ A hB, pool_apply τ univ hB, Measure.restrict_univ]
  exact setLIntegral_le_lintegral _ _

lemma pool_add (τ : Measure Posterior) {A : Set Posterior} (hA : MeasurableSet A) :
    pool τ A + pool τ Aᶜ = pool τ univ := by
  ext B hB
  rw [Measure.add_apply, pool_apply τ A hB, pool_apply τ Aᶜ hB, pool_apply τ univ hB,
    Measure.restrict_univ, lintegral_add_compl _ hA]

lemma pool_eq_G {G : Measure ℝ} [IsFiniteMeasure G] {τ : Measure Posterior} (hτ : IsTest G τ) :
    pool τ univ = G := by
  have := hτ.1
  ext B hB
  rw [pool_apply τ univ hB, Measure.restrict_univ]
  have h2 := hτ.2 B hB
  have hint : Integrable (fun ψ : Posterior => (ψ : Measure ℝ).real B) τ :=
    Integrable.of_bound (meas_eval hB).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun ψ => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  rw [← ENNReal.ofReal_toReal (measure_ne_top G B), ← measureReal_def, ← h2,
    ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ψ => measureReal_nonneg)]
  congr 1; funext ψ
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma ae_post_Θ {G : Measure ℝ} [IsFiniteMeasure G] {τ : Measure Posterior} (hτ : IsTest G τ)
    (hG : G stateSpaceᶜ = 0) : ∀ᵐ ψ : Posterior ∂τ, (ψ : Measure ℝ) stateSpaceᶜ = 0 := by
  have hm : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  have h0 : ∫⁻ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ ∂τ = 0 := by
    rw [← Measure.restrict_univ (μ := τ), ← pool_apply τ univ hm, pool_eq_G hτ, hG]
  exact (lintegral_eq_zero_iff (meas_eval hm)).mp h0


/-- normalized pooled posterior (default `d` if the mass is zero). -/
noncomputable def npool (τ : Measure Posterior) [IsFiniteMeasure τ] (S : Set Posterior)
    (d : Posterior) : Posterior :=
  if h : τ S ≠ 0 then ⟨(τ S)⁻¹ • pool τ S, ⟨by
    rw [Measure.smul_apply, pool_univ, smul_eq_mul, ENNReal.inv_mul_cancel h (measure_ne_top _ _)]⟩⟩
  else d

lemma npool_coe (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) : (npool τ S d : Measure ℝ) = (τ S)⁻¹ • pool τ S := by
  simp [npool, h]

lemma npool_null {G : Measure ℝ} [IsFiniteMeasure G] (τ : Measure Posterior) [IsFiniteMeasure τ]
    (hτ : IsTest G τ) {S : Set Posterior} (d : Posterior) (h : τ S ≠ 0) {B : Set ℝ}
    (hB : G B = 0) : (npool τ S d : Measure ℝ) B = 0 := by
  rw [npool_coe τ d h, Measure.smul_apply]
  have : pool τ S B = 0 := measure_mono_null_of_le (pool_le τ S) (by rw [pool_eq_G hτ]; exact hB)
  simp [this]
where
  measure_mono_null_of_le {μ ν : Measure ℝ} (hle : μ ≤ ν) {B : Set ℝ} (hB : ν B = 0) : μ B = 0 :=
    le_antisymm ((Measure.le_iff'.mp hle B).trans hB.le) (zero_le)

lemma npool_int (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    ∫ x, f x ∂(npool τ S d : Measure ℝ) =
      (τ.real S)⁻¹ * ∫ ψ in S, ∫ x, f x ∂(ψ : Measure ℝ) ∂τ := by
  rw [npool_coe τ d h, integral_smul_measure, pool_int τ S hf hb, ENNReal.toReal_inv,
    smul_eq_mul, measureReal_def]

lemma npool_real (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S ≠ 0) (B : Set ℝ) :
    τ.real S * (npool τ S d : Measure ℝ).real B = (pool τ S).real B := by
  rw [measureReal_def, measureReal_def, npool_coe τ d h, Measure.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ← mul_assoc, ← ENNReal.toReal_mul,
    ENNReal.mul_inv_cancel h (measure_ne_top _ _), ENNReal.toReal_one, one_mul, measureReal_def]

lemma two_int {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x y : Posterior) (f : Posterior → ℝ) :
    ∫ ψ, f ψ ∂(a • Measure.dirac x + b • Measure.dirac y) = a.toReal * f x + b.toReal * f y := by
  have i1 : Integrable f (a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ha
  have i2 : Integrable f (b • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure hb
  rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, smul_eq_mul, smul_eq_mul]

lemma two_supp (a b : ℝ≥0∞) (x y : Posterior) :
    realizable (a • Measure.dirac x + b • Measure.dirac y) ⊆ {x, y} := by
  apply Measure.support_subset_of_isClosed (Set.toFinite _).isClosed
  rw [mem_ae_iff]
  have hm : MeasurableSet ({x, y} : Set Posterior)ᶜ := (Set.toFinite _).measurableSet.compl
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply' _ hm,
    Measure.dirac_apply' _ hm]
  simp

end PostLib
end UnanimousConsent
namespace UCAcc

/-- Acceptance intersection lemma. -/
lemma upset_mass {F : Measure ℝ} [IsFiniteMeasure F] {Λ L : Set ℝ} (hΛ : F Λᶜ = 0)
    (hLΛ : L ⊆ Λ) (hup : ∀ l ∈ L, ∀ l' ∈ Λ, l ≤ l' → l' ∈ L) {r : ℝ} (hrΛ : r ≤ F.real Λ)
    (hr : ∀ x ∈ Λ \ L, r ≤ F.real (Ioi x)) : r ≤ F.real L := by
  set D := Λ \ L with hD
  have key : ∀ s : ℝ, (∀ l ∈ Λ, s < l → l ∈ L) → F.real (Ioi s) ≤ F.real L := by
    intro s hs
    calc F.real (Ioi s) = F.real (Ioi s ∩ Λ) := by
          rw [measureReal_def, measureReal_def, measure_inter_conull hΛ]
      _ ≤ F.real L := measureReal_mono (fun l hl => hs l hl.2 hl.1)
  have key2 : ∀ s : ℝ, (∀ l ∈ Λ, s ≤ l → l ∈ L) → F.real (Ici s) ≤ F.real L := by
    intro s hs
    calc F.real (Ici s) = F.real (Ici s ∩ Λ) := by
          rw [measureReal_def, measureReal_def, measure_inter_conull hΛ]
      _ ≤ F.real L := measureReal_mono (fun l hl => hs l hl.2 hl.1)
  rcases D.eq_empty_or_nonempty with hDe | hDne
  · have : L = Λ := by
      apply Subset.antisymm hLΛ; intro l hl
      by_contra h; exact (hDe ▸ (show l ∈ D from ⟨hl, h⟩) : l ∈ (∅ : Set ℝ))
    rw [this]; exact hrΛ
  by_cases hbdd : BddAbove D
  · set s := sSup D
    by_cases hsD : s ∈ D
    · refine (hr s hsD).trans (key s fun l hl hsl => ?_)
      by_contra h
      exact not_le.mpr hsl (le_csSup hbdd ⟨hl, h⟩)
    · obtain ⟨x, _, hx, hxD⟩ := exists_seq_tendsto_sSup hDne hbdd
      have hlt : ∀ n, x n < s := fun n =>
        lt_of_le_of_ne (le_csSup hbdd (hxD n)) (fun h => hsD (h ▸ hxD n))
      -- `Ioi (x n)` decreases to `Ici s` along a subsequence; use the limit inequality
      have hlim : Tendsto (fun n => F.real (Ioi (x n))) atTop (𝓝 (F.real (Ici s))) := by
        -- monotone x, so Ioi (x n) antitone
        have hmono : Antitone (fun n => Ioi (x n)) := fun a b hab => Ioi_subset_Ioi (‹Monotone x› hab)
        have hinter : (⋂ n, Ioi (x n)) = Ici s := by
          ext l; simp only [mem_iInter, mem_Ioi, mem_Ici]
          constructor
          · intro h; exact le_of_tendsto' hx (fun n => (h n).le)
          · intro h n; exact lt_of_lt_of_le (hlt n) h
        have := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ioi.nullMeasurableSet)
          hmono ⟨0, measure_ne_top _ _⟩
        rw [hinter] at this
        simpa [Function.comp_def, measureReal_def] using
          (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
      refine (ge_of_tendsto' hlim (fun n => hr (x n) (hxD n))).trans ?_
      exact key2 s fun l hl hsl => by
          by_contra h
          have : l ≤ s := le_csSup hbdd ⟨hl, h⟩
          exact hsD (le_antisymm this hsl ▸ ⟨hl, h⟩)
  · -- `D` unbounded: `r ≤ 0`
    have hex : ∀ n : ℕ, ∃ x ∈ D, (n : ℝ) ≤ x := by
      intro n; by_contra h; push Not at h; exact hbdd ⟨n, fun x hx => (h x hx).le⟩
    choose x hxD hxn using hex
    have hlim : Tendsto (fun n : ℕ => F.real (Ioi (n : ℝ))) atTop (𝓝 0) := by
      have hmono : Antitone (fun n : ℕ => Ioi (n : ℝ)) := fun a b hab =>
        Ioi_subset_Ioi (by exact_mod_cast hab)
      have hinter : (⋂ n : ℕ, Ioi (n : ℝ)) = ∅ := by
        ext l; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
        obtain ⟨n, hn⟩ := exists_nat_ge l; exact ⟨n, hn⟩
      have := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ioi.nullMeasurableSet)
        hmono ⟨0, measure_ne_top _ _⟩
      rw [hinter, measure_empty] at this
      simpa [Function.comp_def, measureReal_def] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp this
    have : r ≤ 0 := ge_of_tendsto' hlim (fun n =>
      (hr (x n) (hxD n)).trans (measureReal_mono (Ioi_subset_Ioi (hxn n)) (measure_ne_top _ _)))
    exact this.trans measureReal_nonneg

end UCAcc
namespace UCNP

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma cont_Ici (hμ : ∀ x, μ {x} = 0) {h : ℝ → ℝ} (hh : Integrable h μ) :
    Continuous (fun t => ∫ x in Ici t, h x ∂μ) := by
  simp_rw [← integral_indicator measurableSet_Ici]
  rw [continuous_iff_continuousAt]
  intro t0
  apply continuousAt_of_dominated (bound := fun x => ‖h x‖)
  · exact Eventually.of_forall fun t => (hh.indicator measurableSet_Ici).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ici t
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · exact hh.norm
  · have : ∀ᵐ x ∂μ, x ≠ t0 := by rw [ae_iff]; simpa using hμ t0
    filter_upwards [this] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · have e : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        simp [indicator, not_le.mpr (show x < t from ht)]
      exact continuousAt_const.congr e
    · have e : (fun _ : ℝ => h x) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        simp [indicator, (show t ≤ x from le_of_lt ht)]
      exact continuousAt_const.congr e

/-- the Neyman–Pearson family. -/
def Pc (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | 0 < f x + c * g x}
def Zp (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | f x + c * g x = 0 ∧ 0 < g x}
def Zn (f g : ℝ → ℝ) (c : ℝ) : Set ℝ := {x | f x + c * g x = 0 ∧ g x < 0}
def Rcs (f g : ℝ → ℝ) (c s : ℝ) : Set ℝ := Pc f g c ∪ (Zp f g c ∩ Iio s) ∪ (Zn f g c ∩ Ici s)

variable {f g : ℝ → ℝ}

lemma meas_Pc (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Pc f g c) :=
  measurableSet_lt measurable_const (hf.add (hg.const_mul c))
lemma meas_Zp (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Zp f g c) :=
  (measurableSet_eq_fun (hf.add (hg.const_mul c)) measurable_const).inter
    (measurableSet_lt measurable_const hg)
lemma meas_Zn (hf : Measurable f) (hg : Measurable g) (c : ℝ) : MeasurableSet (Zn f g c) :=
  (measurableSet_eq_fun (hf.add (hg.const_mul c)) measurable_const).inter
    (measurableSet_lt hg measurable_const)
lemma meas_Rcs (hf : Measurable f) (hg : Measurable g) (c s : ℝ) : MeasurableSet (Rcs f g c s) :=
  ((meas_Pc hf hg c).union ((meas_Zp hf hg c).inter measurableSet_Iio)).union
    ((meas_Zn hf hg c).inter measurableSet_Ici)

/-- `(f + c g) 1_R = (f + c g)^+`. -/
lemma indicator_Rcs (c s x : ℝ) :
    (Rcs f g c s).indicator (fun x => f x + c * g x) x = max (f x + c * g x) 0 := by
  by_cases hx : x ∈ Rcs f g c s
  · rw [indicator_of_mem hx]
    rcases hx with (hx | hx) | hx
    · exact (max_eq_left (le_of_lt hx)).symm
    · rw [hx.1.1]; simp
    · rw [hx.1.1]; simp
  · rw [indicator_of_notMem hx]
    have : ¬ (0 < f x + c * g x) := fun h => hx (Or.inl (Or.inl h))
    exact (max_eq_right (not_lt.mp this)).symm

lemma int_Rcs_lin (hfi : Integrable f μ) (hgi : Integrable g μ) (hf : Measurable f)
    (hg : Measurable g) (c s : ℝ) :
    ∫ x in Rcs f g c s, f x ∂μ + c * ∫ x in Rcs f g c s, g x ∂μ =
      ∫ x, max (f x + c * g x) 0 ∂μ := by
  rw [← integral_const_mul, ← integral_add hfi.integrableOn (hgi.const_mul c).integrableOn,
    ← integral_indicator (meas_Rcs hf hg c s)]
  congr 1; funext x; exact indicator_Rcs c s x


lemma disj_PZp {c x : ℝ} (h1 : x ∈ Pc f g c) (h2 : x ∈ Zp f g c) : False := by
  simp only [Pc, Zp, mem_setOf_eq] at h1 h2; linarith [h2.1]
lemma disj_PZn {c x : ℝ} (h1 : x ∈ Pc f g c) (h2 : x ∈ Zn f g c) : False := by
  simp only [Pc, Zn, mem_setOf_eq] at h1 h2; linarith [h2.1]
lemma disj_ZpZn {c x : ℝ} (h1 : x ∈ Zp f g c) (h2 : x ∈ Zn f g c) : False := by
  simp only [Zp, Zn, mem_setOf_eq] at h1 h2; linarith [h1.2, h2.2]

lemma indicator_Rcs_g (c s x : ℝ) :
    (Rcs f g c s).indicator g x = (Pc f g c ∪ Zp f g c).indicator g x
      - (Ici s).indicator ((Zp f g c).indicator g) x + (Ici s).indicator ((Zn f g c).indicator g) x := by
  by_cases hP : x ∈ Pc f g c
  · have hx : x ∈ Rcs f g c s := Or.inl (Or.inl hP)
    have hzp : x ∉ Zp f g c := fun h => disj_PZp hP h
    have hzn : x ∉ Zn f g c := fun h => disj_PZn hP h
    simp [indicator, hx, hP, hzp, hzn]
  by_cases hp : x ∈ Zp f g c
  · have hzn : x ∉ Zn f g c := fun h => disj_ZpZn hp h
    by_cases hs : x ∈ Ici s
    · have hx : x ∉ Rcs f g c s := by
        rintro ((h | h) | h)
        · exact hP h
        · exact not_lt.mpr (mem_Ici.mp hs) h.2
        · exact hzn h.1
      simp [indicator, hx, hp, hzn, hs]
    · have hx : x ∈ Rcs f g c s := Or.inl (Or.inr ⟨hp, mem_Iio.mpr (not_le.mp hs)⟩)
      simp [indicator, hx, hp, hzn, hs]
  by_cases hn : x ∈ Zn f g c
  · by_cases hs : x ∈ Ici s
    · have hx : x ∈ Rcs f g c s := Or.inr ⟨hn, hs⟩
      simp [indicator, hx, hp, hn, hs, hP]
    · have hx : x ∉ Rcs f g c s := by
        rintro ((h | h) | h)
        · exact hP h
        · exact hp h.1
        · exact hs h.2
      simp [indicator, hx, hp, hn, hs, hP]
  · have hx : x ∉ Rcs f g c s := by
      rintro ((h | h) | h)
      · exact hP h
      · exact hp h.1
      · exact hn h.1
    simp [indicator, hx, hp, hn, hP]

lemma cont_k (hμ : ∀ x, μ {x} = 0) (hgi : Integrable g μ) (hf : Measurable f) (hg : Measurable g)
    (c : ℝ) : Continuous (fun s => ∫ x in Rcs f g c s, g x ∂μ) := by
  have hzp := hgi.indicator (meas_Zp hf hg c)
  have hzn := hgi.indicator (meas_Zn hf hg c)
  have hpz := hgi.indicator ((meas_Pc hf hg c).union (meas_Zp hf hg c))
  have e : (fun s => ∫ x in Rcs f g c s, g x ∂μ) = fun s =>
      ∫ x, (Pc f g c ∪ Zp f g c).indicator g x ∂μ
        - ∫ x in Ici s, (Zp f g c).indicator g x ∂μ + ∫ x in Ici s, (Zn f g c).indicator g x ∂μ := by
    funext s
    rw [← integral_indicator (meas_Rcs hf hg c s), ← integral_indicator measurableSet_Ici,
      ← integral_indicator measurableSet_Ici]
    have hB := hzp.indicator (measurableSet_Ici (a := s))
    have hC := hzn.indicator (measurableSet_Ici (a := s))
    calc ∫ x, (Rcs f g c s).indicator g x ∂μ
        = ∫ x, ((Pc f g c ∪ Zp f g c).indicator g x
            - (Ici s).indicator ((Zp f g c).indicator g) x
            + (Ici s).indicator ((Zn f g c).indicator g) x) ∂μ := by
          congr 1; funext x; exact indicator_Rcs_g c s x
      _ = _ := by
          rw [integral_add (f := fun x => (Pc f g c ∪ Zp f g c).indicator g x
            - (Ici s).indicator ((Zp f g c).indicator g) x) (hpz.sub hB) hC, integral_sub hpz hB]
  rw [e]
  exact (continuous_const.sub (cont_Ici hμ hzp)).add (cont_Ici hμ hzn)


lemma lim_sets {S : ℕ → Set ℝ} {L : Set ℝ} (hS : ∀ n, MeasurableSet (S n)) (hL : MeasurableSet L)
    (hconv : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ S n ↔ x ∈ L)) {h : ℝ → ℝ} (hh : Integrable h μ) :
    Tendsto (fun n => ∫ x in S n, h x ∂μ) atTop (𝓝 (∫ x in L, h x ∂μ)) := by
  simp_rw [← integral_indicator (hS _), ← integral_indicator hL]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖h x‖)
  · exact fun n => (hh.indicator (hS n)).aestronglyMeasurable
  · exact hh.norm
  · intro n; refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S n
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · filter_upwards [hconv] with x hx
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hx] with n hn
    by_cases h1 : x ∈ L
    · rw [indicator_of_mem (hn.mpr h1), indicator_of_mem h1]
    · rw [indicator_of_notMem (fun h => h1 (hn.mp h)), indicator_of_notMem h1]

lemma ptwise_right {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hgt : ∀ n, c0 < c n)
    (x : ℝ) : ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ Pc f g c0 ∪ Zp f g c0) := by
  have ht : Tendsto (fun n => f x + c n * g x) atTop (𝓝 (f x + c0 * g x)) :=
    tendsto_const_nhds.add (hc.mul_const _)
  simp only [Pc, Zp, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (f x + c0 * g x) 0 with hd | hd | hd
  · filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.1]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    have e : f x + c n * g x = (c n - c0) * g x := by linarith
    have hpos := sub_pos.mpr (hgt n)
    rw [e]
    rcases lt_trichotomy (g x) 0 with hg | hg | hg
    · constructor
      · rintro (h | h)
        · nlinarith
        · linarith [h.2]
      · rintro (h | h) <;> [linarith; linarith [h.2]]
    · have hf0 : f x = 0 := by rw [hg] at hd; linarith
      simp [hg, hf0]
    · constructor
      · intro _; exact Or.inr ⟨hd, hg⟩
      · intro _; exact Or.inl (mul_pos hpos hg)
  · filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
    exact ⟨fun _ => Or.inl hd, fun _ => Or.inl hn⟩

lemma ptwise_left {c : ℕ → ℝ} {c0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hlt : ∀ n, c n < c0)
    (x : ℝ) : ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ Pc f g c0 ∪ Zn f g c0) := by
  have ht : Tendsto (fun n => f x + c n * g x) atTop (𝓝 (f x + c0 * g x)) :=
    tendsto_const_nhds.add (hc.mul_const _)
  simp only [Pc, Zp, Zn, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (f x + c0 * g x) 0 with hd | hd | hd
  · filter_upwards [ht.eventually (gt_mem_nhds hd)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.1]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    have e : f x + c n * g x = (c n - c0) * g x := by linarith
    have hneg := sub_neg.mpr (hlt n)
    rw [e]
    rcases lt_trichotomy (g x) 0 with hg | hg | hg
    · constructor
      · intro _; exact Or.inr ⟨hd, hg⟩
      · intro _; exact Or.inl (mul_pos_of_neg_of_neg hneg hg)
    · have hf0 : f x = 0 := by rw [hg] at hd; linarith
      simp [hg, hf0]
    · constructor
      · rintro (h | h)
        · nlinarith
        · exact absurd h.1 (by nlinarith)
      · rintro (h | h) <;> [linarith; linarith [h.2]]
  · filter_upwards [ht.eventually (lt_mem_nhds hd)] with n hn
    exact ⟨fun _ => Or.inl hd, fun _ => Or.inl hn⟩

lemma ptwise_top {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) (x : ℝ) :
    ∀ᶠ n in atTop, (x ∈ Pc f g (c n) ∪ Zp f g (c n) ↔ x ∈ {y | 0 < g y} ∪ {y | g y = 0 ∧ 0 < f y}) := by
  simp only [Pc, Zp, mem_union, mem_setOf_eq]
  rcases lt_trichotomy (g x) 0 with hg | hg | hg
  · have ht : Tendsto (fun n => f x + c n * g x) atTop atBot :=
      tendsto_atBot_add_const_left _ _ (hc.atTop_mul_const_of_neg hg)
    filter_upwards [ht.eventually (eventually_lt_atBot 0)] with n hn
    constructor
    · rintro (h | h) <;> [linarith; linarith [h.2]]
    · rintro (h | h) <;> [linarith; linarith [h.1]]
  · refine Eventually.of_forall fun n => ?_
    simp [hg]
  · have ht : Tendsto (fun n => f x + c n * g x) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (hc.atTop_mul_const hg)
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
    exact ⟨fun _ => Or.inl hg, fun _ => Or.inl hn⟩


lemma Rcs_two {c x : ℝ} (hx : x < 2) : (x ∈ Rcs f g c 2 ↔ x ∈ Pc f g c ∪ Zp f g c) := by
  simp only [Rcs, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr h.1
    · exact absurd h.2 (not_le.mpr hx)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨h, hx⟩)

lemma Rcs_mtwo {c x : ℝ} (hx : -2 < x) : (x ∈ Rcs f g c (-2) ↔ x ∈ Pc f g c ∪ Zn f g c) := by
  simp only [Rcs, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
  constructor
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact absurd h.2 (not_lt.mpr hx.le)
    · exact Or.inr h.1
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr ⟨h, hx.le⟩

/-- **Neyman–Pearson domination.** -/
theorem np_domination (hμ : ∀ x, μ {x} = 0) (hsupp : μ (Icc (-1 : ℝ) 1)ᶜ = 0)
    (hfi : Integrable f μ) (hgi : Integrable g μ) (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (h1 : ∀ c, 0 ≤ c → a + c * b ≤ ∫ x, max (f x + c * g x) 0 ∂μ)
    (h2 : b ≤ ∫ x, max (g x) 0 ∂μ) :
    ∃ R, MeasurableSet R ∧ a ≤ ∫ x in R, f x ∂μ ∧ b ≤ ∫ x in R, g x ∂μ := by
  have hae : ∀ᵐ x ∂μ, x ∈ Ioo (-2 : ℝ) 2 := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hsupp
    intro h; exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
  -- value of `f` on an NP set
  have fval : ∀ c s, ∫ x in Rcs f g c s, f x ∂μ =
      ∫ x, max (f x + c * g x) 0 ∂μ - c * ∫ x in Rcs f g c s, g x ∂μ := by
    intro c s; rw [← int_Rcs_lin hfi hgi hf hg c s]; ring
  -- exact hit
  have hit : ∀ c s, 0 ≤ c → ∫ x in Rcs f g c s, g x ∂μ = b →
      ∃ R, MeasurableSet R ∧ a ≤ ∫ x in R, f x ∂μ ∧ b ≤ ∫ x in R, g x ∂μ := by
    intro c s hc he
    refine ⟨_, meas_Rcs hf hg c s, ?_, he.ge⟩
    rw [fval, he]; linarith [h1 c hc]
  by_cases h0 : b ≤ ∫ x in Rcs f g 0 2, g x ∂μ
  · refine ⟨_, meas_Rcs hf hg 0 2, ?_, h0⟩
    rw [fval]; have := h1 0 le_rfl; simp only [zero_mul, add_zero] at this ⊢; linarith
  push Not at h0
  set C : Set ℝ := {c | 0 ≤ c ∧ ∫ x in Rcs f g c 2, g x ∂μ < b} with hC
  have hC0 : (0:ℝ) ∈ C := ⟨le_rfl, h0⟩
  by_cases hbdd : BddAbove C
  · -- bounded case
    have hcs0 : 0 ≤ sSup C := le_csSup hbdd hC0
    -- right limit: hi(c*) ≥ b
    have hhi : b ≤ ∫ x in Rcs f g (sSup C) 2, g x ∂μ := by
      let cn : ℕ → ℝ := fun n => sSup C + 1 / ((n:ℝ) + 1)
      have hcn : Tendsto cn atTop (𝓝 (sSup C)) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_add (sSup C)
        simpa [cn] using this
      have hgt : ∀ n, sSup C < cn n := fun n => by
        simp only [cn]; have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
      have hlim := lim_sets (μ := μ) (S := fun n => Rcs f g (cn n) 2) (L := Rcs f g (sSup C) 2)
        (fun n => meas_Rcs hf hg _ _) (meas_Rcs hf hg _ _) (by
          filter_upwards [hae] with x hx
          filter_upwards [ptwise_right (f := f) (g := g) hcn hgt x] with n hn
          rw [Rcs_two hx.2, Rcs_two hx.2]; exact hn) hgi
      refine ge_of_tendsto' hlim (fun n => ?_)
      by_contra hlt; push Not at hlt
      have : cn n ≤ sSup C := le_csSup hbdd ⟨by linarith [hgt n], hlt⟩
      linarith [hgt n]
    have hnot : sSup C ∉ C := fun h => absurd hhi (not_le.mpr h.2)
    have hpos : 0 < sSup C := lt_of_le_of_ne hcs0 (fun h => hnot (h ▸ hC0))
    -- left limit: lo(c*) ≤ b
    have hlo : ∫ x in Rcs f g (sSup C) (-2), g x ∂μ ≤ b := by
      obtain ⟨u, _, hu, huC⟩ := exists_seq_tendsto_sSup ⟨0, hC0⟩ hbdd
      have hlt : ∀ n, u n < sSup C := fun n =>
        lt_of_le_of_ne (le_csSup hbdd (huC n)) (fun h => hnot (h ▸ huC n))
      have hlim := lim_sets (μ := μ) (S := fun n => Rcs f g (u n) 2) (L := Rcs f g (sSup C) (-2))
        (fun n => meas_Rcs hf hg _ _) (meas_Rcs hf hg _ _) (by
          filter_upwards [hae] with x hx
          filter_upwards [ptwise_left (f := f) (g := g) hu hlt x] with n hn
          rw [Rcs_two hx.2, Rcs_mtwo hx.1]; exact hn) hgi
      exact le_of_tendsto' hlim (fun n => (huC n).2.le)
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show (-2:ℝ) ≤ 2 by norm_num)
      ((cont_k hμ hgi hf hg (sSup C)).continuousOn) ⟨hlo, hhi⟩
    exact hit _ _ hcs0 hs
  · -- unbounded case
    have hex : ∀ n : ℕ, ∃ c ∈ C, (n:ℝ) < c := by
      intro n; by_contra h; push Not at h; exact hbdd ⟨n, h⟩
    choose cn hcnC hcnn using hex
    have hcn : Tendsto cn atTop atTop :=
      tendsto_atTop_mono (fun n => (hcnn n).le) tendsto_natCast_atTop_atTop
    let L : Set ℝ := {y | 0 < g y} ∪ {y | g y = 0 ∧ 0 < f y}
    have hL : MeasurableSet L := (measurableSet_lt measurable_const hg).union
      ((measurableSet_eq_fun hg measurable_const).inter (measurableSet_lt measurable_const hf))
    have hconv : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, (x ∈ (fun n => Rcs f g (cn n) 2) n ↔ x ∈ L) := by
      filter_upwards [hae] with x hx
      filter_upwards [ptwise_top (f := f) (g := g) hcn x] with n hn
      rw [Rcs_two hx.2]; exact hn
    have hlimf := lim_sets (fun n => meas_Rcs hf hg _ _) hL hconv hfi
    refine ⟨L, hL, ge_of_tendsto' hlimf (fun n => ?_), ?_⟩
    · rw [fval]
      have := h1 (cn n) (hcnC n).1
      have h3 := (hcnC n).2
      nlinarith [(hcnC n).1]
    · have e : ∫ x in L, g x ∂μ = ∫ x, max (g x) 0 ∂μ := by
        rw [← integral_indicator hL]; congr 1; funext x
        by_cases hx : x ∈ L
        · rw [indicator_of_mem hx]
          rcases hx with h | h
          · exact (max_eq_left (le_of_lt h)).symm
          · rw [h.1]; simp
        · rw [indicator_of_notMem hx]
          have : ¬ 0 < g x := fun h => hx (Or.inl h)
          exact (max_eq_right (not_lt.mp this)).symm
      rw [e]; exact h2

end UCNP

namespace UnanimousConsent
namespace T1
open PostLib

lemma ind_bdd {h : ℝ → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ θ ∈ stateSpace, |h θ| ≤ C) (x : ℝ) :
    |stateSpace.indicator h x| ≤ C := by
  by_cases hx : x ∈ stateSpace
  · rw [indicator_of_mem hx]; exact hC x hx
  · rw [indicator_of_notMem hx]; simpa using hC0

lemma int_ind (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) (h : ℝ → ℝ) :
    ∫ x, h x ∂(ψ : Measure ℝ) = ∫ x, stateSpace.indicator h x ∂(ψ : Measure ℝ) := by
  apply integral_congr_ae
  have : ∀ᵐ x ∂(ψ : Measure ℝ), x ∈ stateSpace := by rw [ae_iff]; exact hψ
  filter_upwards [this] with x hx
  rw [indicator_of_mem hx]

variable (E : Env) (hE : E.Standing)
include hE

lemma Cu_spec : ∃ C, 0 ≤ C ∧ ∀ θ ∈ stateSpace, |E.u θ| ≤ C := by
  obtain ⟨C, hC⟩ := hE.u_bdd
  obtain ⟨θ, hθ, _⟩ := hE.u_neg
  exact ⟨C, (abs_nonneg _).trans (hC θ hθ), hC⟩

lemma Cv_spec : ∃ C, 0 ≤ C ∧ ∀ θ ∈ stateSpace, ∀ l ∈ E.Λ, |E.v θ l| ≤ C := by
  obtain ⟨C, hC⟩ := hE.v_bdd
  by_cases hΛ : E.Λ.Nonempty
  · obtain ⟨l, hl⟩ := hΛ
    obtain ⟨θ, hθ, _⟩ := hE.v_neg l hl
    exact ⟨C, (abs_nonneg _).trans (hC θ hθ l hl), hC⟩
  · refine ⟨0, le_rfl, fun θ _ l hl => absurd ⟨l, hl⟩ hΛ⟩

lemma vl_meas (l : ℝ) : Measurable (fun θ => E.v θ l) :=
  hE.v_meas.comp (measurable_id.prodMk measurable_const)

/-- acceptance is an up-set. -/
lemma acc_up (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) {l l' : ℝ} (hl : l ∈ E.Λ)
    (hl' : l' ∈ E.Λ) (hle : l ≤ l') (h : 0 ≤ agentGain E.v l ψ) : 0 ≤ agentGain E.v l' ψ := by
  obtain ⟨C, hC0, hC⟩ := Cv_spec E hE
  unfold agentGain at *
  rw [int_ind ψ hψ] at h ⊢
  refine h.trans (integral_mono (intg_bdd ψ ((vl_meas E hE l).indicator measurableSet_Icc)
    (ind_bdd hC0 fun θ hθ => hC θ hθ l hl))
    (intg_bdd ψ ((vl_meas E hE l').indicator measurableSet_Icc)
    (ind_bdd hC0 fun θ hθ => hC θ hθ l' hl')) fun x => ?_)
  by_cases hx : x ∈ stateSpace
  · simp only [indicator_of_mem hx]
    exact (hE.v_strictMono x hx).monotoneOn hl hl' hle
  · simp [indicator_of_notMem hx]


omit hE in
lemma q_nonneg (ψ : Posterior) : 0 ≤ acceptProb E ψ := measureReal_nonneg

section trust
variable {τ : Measure Posterior} {P : Set Posterior} (htr : E.IsTrustworthy τ P)
include htr
omit hE

lemma tr2 {ψ : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) :
    0 ≤ meanPayoff E.u ψ * acceptProb E ψ := by
  have := htr ψ hR ψ hR
  simp only [deviation, onPath, indicator_of_mem hP] at this
  exact (le_max_left _ _).trans this

lemma tr3 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) (hm : 0 < meanPayoff E.u ψ)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : acceptProb E ψt ≤ acceptProb E ψ := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_mem hP, indicator_of_mem hPt] at this
  exact le_of_mul_le_mul_left ((le_max_right _ _).trans this) hm

lemma tr4 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∉ P)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : meanPayoff E.u ψ * acceptProb E ψt ≤ 0 := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_notMem hP, indicator_of_mem hPt] at this
  exact (le_max_right _ _).trans this

lemma off_A {ψ : Posterior} (hR : ψ ∈ realizable τ) (hm : ψ ∈ P → meanPayoff E.u ψ ≤ 0) :
    onPath (meanPayoff E.u) (acceptProb E) P ψ = 0 := by
  by_cases hP : ψ ∈ P
  · have h1 := tr2 E htr hR hP
    have h2 := hm hP
    have h3 := q_nonneg E ψ
    simp only [onPath, indicator_of_mem hP]
    nlinarith
  · simp [onPath, indicator_of_notMem hP]

end trust


/-- the uninformative outcome with no proposals. -/
lemma trivial_outcome :
    ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
      E.value τ' P' = 0 := by
  have := hE.G_prob
  let ψG : Posterior := ⟨E.G, hE.G_prob⟩
  refine ⟨Measure.dirac ψG, ∅, ⟨⟨inferInstance, fun B _ => ?_⟩, MeasurableSet.empty, ?_⟩, ?_, ?_, ?_⟩
  · rw [integral_dirac]; rfl
  · intro ψ _ ψt _
    simp [deviation, onPath]
  · have h := two_supp 1 0 ψG ψG
    simp only [one_smul, zero_smul, add_zero, insert_eq_of_mem, mem_singleton_iff] at h
    unfold IsBinary
    calc (realizable (Measure.dirac ψG)).encard ≤ ({ψG} : Set Posterior).encard :=
          Set.encard_le_encard h
      _ = 1 := Set.encard_singleton _
      _ ≤ 2 := by norm_num
  · simp
  · simp [Env.value, valueWith, onPath]


omit hE in
lemma int_abs_le (ψ : Posterior) {f : ℝ → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |∫ x, f x ∂(ψ : Measure ℝ)| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := (ψ : Measure ℝ)) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  simpa [Real.norm_eq_abs] using this

omit hE in
lemma npool_default (τ : Measure Posterior) [IsFiniteMeasure τ] {S : Set Posterior} (d : Posterior)
    (h : τ S = 0) : npool τ S d = d := by simp [npool, h]

theorem t1_core (τ : Measure Posterior) (P : Set Posterior) (h : E.IsFeasibleOutcome τ P) :
    ∃ τ' P', E.IsFeasibleOutcome τ' P' ∧ IsBinary τ' ∧ (P' ∩ realizable τ').encard ≤ 1 ∧
      E.value τ P ≤ E.value τ' P' := by
  obtain ⟨hτ, hP, htr⟩ := h
  have := hτ.1
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  have hut : Measurable (stateSpace.indicator E.u) := hE.u_meas.indicator measurableSet_Icc
  have hutb : ∀ x, |stateSpace.indicator E.u x| ≤ Cu := ind_bdd hCu0 hCu
  set mt : Posterior → ℝ := fun ψ => ∫ x, stateSpace.indicator E.u x ∂(ψ : Measure ℝ) with hmt_def
  have hmt : Measurable mt := meas_int hut hutb
  have hmti : Integrable mt τ := Integrable.of_bound hmt.aestronglyMeasurable Cu
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact int_abs_le ψ hutb)
  have hΘc : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  set A : Set Posterior := P ∩ {ψ | 0 < mt ψ} ∩ {ψ : Posterior | (ψ : Measure ℝ) stateSpaceᶜ = 0}
    with hA_def
  have hA : MeasurableSet A := (hP.inter (measurableSet_lt measurable_const hmt)).inter
    (meas_eval hΘc (measurableSet_singleton 0))
  have hm_eq : ∀ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ = 0 → meanPayoff E.u ψ = mt ψ :=
    fun ψ hψ => int_ind ψ hψ E.u
  have hgood : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ ∧ (ψ : Measure ℝ) stateSpaceᶜ = 0 :=
    (realizable_ae τ).and (ae_post_Θ hτ hE.G_supp)
  have hoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A →
      onPath (meanPayoff E.u) (acceptProb E) P ψ = 0 := by
    intro ψ hR hΘ hnA
    apply off_A E htr hR
    intro hPψ; rw [hm_eq ψ hΘ]; by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
  obtain ⟨τ0, P0, h0f, h0b, h0e, h0v⟩ := trivial_outcome E hE
  by_cases hmain : ∃ ψs ∈ A, ψs ∈ realizable τ ∧ 0 < acceptProb E ψs ∧ τ A ≠ 0
  swap
  · refine ⟨τ0, P0, h0f, h0b, h0e, ?_⟩
    rw [h0v]
    have : E.value τ P = 0 := by
      unfold Env.value valueWith
      by_cases hτA : τ A = 0
      · apply integral_eq_zero_of_ae
        have hAc : ∀ᵐ ψ ∂τ, ψ ∉ A := measure_eq_zero_iff_ae_notMem.mp hτA
        filter_upwards [hgood, hAc] with ψ hg hnA
        exact hoff ψ hg.1 hg.2 hnA
      · apply integral_eq_zero_of_ae
        filter_upwards [hgood] with ψ hg
        by_cases hψA : ψ ∈ A
        · have hq0 : acceptProb E ψ = 0 := by
            by_contra hq
            exact hmain ⟨ψ, hψA, hg.1, lt_of_le_of_ne (q_nonneg E ψ) (Ne.symm hq), hτA⟩
          simp [onPath, indicator_of_mem hψA.1.1, hq0]
        · exact hoff ψ hg.1 hg.2 hψA
    rw [this]
  obtain ⟨ψs, hψsA, hψsR, hqs, hτA⟩ := hmain
  have hqc : ∀ ψ ∈ A, ψ ∈ realizable τ → acceptProb E ψ = acceptProb E ψs := by
    intro ψ hψA hψR
    have m1 : 0 < meanPayoff E.u ψ := by rw [hm_eq ψ hψA.2]; exact hψA.1.2
    have m2 : 0 < meanPayoff E.u ψs := by rw [hm_eq ψs hψsA.2]; exact hψsA.1.2
    exact le_antisymm (tr3 E htr hψsR hψsA.1.1 m2 hψR hψA.1.1)
      (tr3 E htr hψR hψA.1.1 m1 hψsR hψsA.1.1)
  have hmoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A → mt ψ ≤ 0 := by
    intro ψ hR hΘ hnA
    by_cases hPψ : ψ ∈ P
    · by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
    · have := tr4 E htr hR hPψ hψsR hψsA.1.1
      rw [hm_eq ψ hΘ] at this
      by_contra hc; push Not at hc; nlinarith
  have hval : E.value τ P = acceptProb E ψs * ∫ ψ in A, mt ψ ∂τ := by
    unfold Env.value valueWith
    rw [← integral_const_mul, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hgood] with ψ hg
    by_cases hψA : ψ ∈ A
    · rw [indicator_of_mem hψA]
      simp only [onPath, indicator_of_mem hψA.1.1]
      rw [hqc ψ hψA hg.1, hm_eq ψ hg.2]; ring
    · rw [indicator_of_notMem hψA]; exact hoff ψ hg.1 hg.2 hψA
  set ψ1 := npool τ A ψs with hψ1_def
  set ψ0 := npool τ Aᶜ ψ1 with hψ0_def
  have hψ1Θ : (ψ1 : Measure ℝ) stateSpaceᶜ = 0 := npool_null τ hτ _ hτA hE.G_supp
  have hτAr : 0 < τ.real A := ENNReal.toReal_pos hτA (measure_ne_top _ _)
  have hmψ1 : meanPayoff E.u ψ1 = (τ.real A)⁻¹ * ∫ ψ in A, mt ψ ∂τ := by
    rw [hm_eq ψ1 hψ1Θ]; exact npool_int τ ψs hτA hut hutb
  have hIA : 0 < ∫ ψ in A, mt ψ ∂τ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hmti.integrableOn]
    · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hτA)
        (measure_mono fun ψ hψ => ⟨hψ.1.2.ne', hψ⟩)
    · filter_upwards [ae_restrict_mem hA] with ψ hψ using hψ.1.2.le
  have hm1pos : 0 < meanPayoff E.u ψ1 := by rw [hmψ1]; positivity
  -- acceptance
  set L : Set ℝ := {l | l ∈ E.Λ ∧ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v l ψ} with hL_def
  have hL : acceptProb E ψs ≤ E.F.real L := by
    refine UCAcc.upset_mass (F := E.F) (L := L) hE.F_supp (fun l hl => hl.1)
      (fun l hl l' hl' hle => ⟨hl', fun ψ hψA hψR =>
        acc_up E hE ψ hψA.2 hl.1 hl' hle (hl.2 ψ hψA hψR)⟩)
      (measureReal_mono (fun l hl => hl.1) (measure_ne_top _ _)) ?_
    intro x hx
    have hxL : ¬ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v x ψ := fun h => hx.2 ⟨hx.1, h⟩
    push Not at hxL
    obtain ⟨ψ, hψA, hψR, hneg⟩ := hxL
    rw [← hqc ψ hψA hψR]
    refine measureReal_mono (fun l hl => ?_) (measure_ne_top _ _)
    by_contra hlx
    exact absurd (acc_up E hE ψ hψA.2 hl.1 hx.1 (not_lt.mp hlx) hl.2) (not_le.mpr hneg)
  have hLacc : L ⊆ {l | l ∈ E.Λ ∧ 0 ≤ agentGain E.v l ψ1} := by
    intro l hl
    refine ⟨hl.1, ?_⟩
    obtain ⟨Cv, hCv0, hCv⟩ := Cv_spec E hE
    unfold agentGain
    rw [int_ind ψ1 hψ1Θ, npool_int τ ψs hτA (f := stateSpace.indicator (fun θ => E.v θ l))
      ((vl_meas E hE l).indicator measurableSet_Icc)
      (ind_bdd hCv0 fun θ hθ => hCv θ hθ l hl.1)]
    apply mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA] with ψ hg hψA
    rw [← int_ind ψ hg.2]; exact hl.2 ψ hψA hg.1
  have hq1 : acceptProb E ψs ≤ acceptProb E ψ1 :=
    hL.trans (measureReal_mono hLacc (measure_ne_top _ _))
  have hm0 : τ Aᶜ ≠ 0 → meanPayoff E.u ψ0 ≤ 0 := by
    intro h
    have hψ0Θ : (ψ0 : Measure ℝ) stateSpaceᶜ = 0 := npool_null τ hτ ψ1 h hE.G_supp
    rw [hm_eq ψ0 hψ0Θ, hmt_def]
    simp only
    rw [npool_int τ ψ1 h hut hutb]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg)
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA.compl] with ψ hg hψ
    exact hmoff ψ hg.1 hg.2 hψ
  -- the new outcome
  refine ⟨(τ A) • Measure.dirac ψ1 + (τ Aᶜ) • Measure.dirac ψ0, {ψ1}, ⟨⟨IsProbabilityMeasure.mk ?_, fun B hB => ?_⟩,
    measurableSet_singleton _, ?_⟩, ?_, ?_, ?_⟩
  · simp [Measure.add_apply, measure_add_measure_compl hA]
  · rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      npool_real τ ψs hτA B]
    have h2 : τ.real Aᶜ * (ψ0 : Measure ℝ).real B = (pool τ Aᶜ).real B := by
      by_cases h : τ Aᶜ = 0
      · have hp : pool τ Aᶜ = 0 := by
          rw [← Measure.measure_univ_eq_zero, pool_univ]; exact h
        rw [hp, measureReal_def, h]; simp
      · exact npool_real τ ψ1 h B
    rw [h2, ← pool_eq_G hτ, ← pool_add τ hA, measureReal_def, measureReal_def, measureReal_def,
      Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  · intro ψ hψ ψt _
    have hψ' := two_supp _ _ ψ1 ψ0 hψ
    have hind : ({ψ1} : Set Posterior).indicator (acceptProb E) ψt ≤ acceptProb E ψ1 := by
      by_cases ht : ψt = ψ1
      · rw [ht, indicator_of_mem (mem_singleton _)]
      · rw [indicator_of_notMem (show ψt ∉ ({ψ1} : Set Posterior) from ht)]; exact q_nonneg E _
    have hind0 : 0 ≤ ({ψ1} : Set Posterior).indicator (acceptProb E) ψt :=
      indicator_nonneg (fun _ _ => q_nonneg E _) _
    by_cases h1 : ψ = ψ1
    · rw [h1]
      simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ1)]
      exact max_le (mul_nonneg hm1pos.le (q_nonneg E _))
        (mul_le_mul_of_nonneg_left hind hm1pos.le)
    · have h0 : ψ = ψ0 := by
        rcases hψ' with h | h
        · exact absurd h h1
        · exact h
      have hc : τ Aᶜ ≠ 0 := by
        intro hc; apply h1; rw [h0, hψ0_def, npool_default τ ψ1 hc]
      simp only [deviation, onPath, indicator_of_notMem (show ψ ∉ ({ψ1} : Set Posterior) from h1)]
      rw [h0]
      exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg (hm0 hc) hind0)
  · unfold IsBinary
    calc (realizable _).encard ≤ ({ψ1, ψ0} : Set Posterior).encard :=
          Set.encard_le_encard (two_supp _ _ _ _)
      _ ≤ ({ψ0} : Set Posterior).encard + 1 := Set.encard_insert_le _ _
      _ = 2 := by rw [Set.encard_singleton]; rfl
  · calc (({ψ1} : Set Posterior) ∩ _).encard ≤ ({ψ1} : Set Posterior).encard :=
          Set.encard_le_encard inter_subset_left
      _ = 1 := Set.encard_singleton _
  · rw [hval]
    unfold Env.value valueWith
    rw [two_int (measure_ne_top _ _) (measure_ne_top _ _)]
    have hp1 : onPath (meanPayoff E.u) (acceptProb E) {ψ1} ψ1 =
        meanPayoff E.u ψ1 * acceptProb E ψ1 := by
      simp [onPath]
    have hp0 : 0 ≤ onPath (meanPayoff E.u) (acceptProb E) {ψ1} ψ0 := by
      by_cases h : ψ0 = ψ1
      · rw [h, hp1]; exact mul_nonneg hm1pos.le (q_nonneg E _)
      · simp [onPath, h]
    rw [hp1, ← measureReal_def, ← measureReal_def]
    have e1 : τ.real A * meanPayoff E.u ψ1 = ∫ ψ in A, mt ψ ∂τ := by
      rw [hmψ1]; field_simp
    have k1 : τ.real A * (meanPayoff E.u ψ1 * acceptProb E ψ1) =
        (∫ ψ in A, mt ψ ∂τ) * acceptProb E ψ1 := by rw [← e1]; ring
    have k2 := mul_le_mul_of_nonneg_left hq1 hIA.le
    have k3 := mul_nonneg (measureReal_nonneg (μ := τ) (s := Aᶜ)) hp0
    rw [k1]; nlinarith

end T1
end UnanimousConsent

namespace UnanimousConsent
namespace T2
open PostLib T1

lemma seq_exists (S : Set ℝ) (hne : S.Nonempty) :
    ∃ l : ℕ → ℝ, Antitone l ∧ (∀ n, l n ∈ S) ∧ ∀ x ∈ S, ∃ n, l n ≤ x := by
  have hy : ∃ y : ℕ → ℝ, (∀ n, y n ∈ S) ∧ ∀ x ∈ S, ∃ n, y n ≤ x := by
    by_cases hb : BddBelow S
    · by_cases hs : sInf S ∈ S
      · exact ⟨fun _ => sInf S, fun _ => hs, fun x hx => ⟨0, csInf_le hb hx⟩⟩
      · have hex : ∀ n : ℕ, ∃ y ∈ S, y < sInf S + 1 / ((n:ℝ) + 1) := fun n =>
          exists_lt_of_csInf_lt hne (by have : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
                                        linarith)
        choose y hyS hylt using hex
        refine ⟨y, hyS, fun x hx => ?_⟩
        have hgt : sInf S < x := lt_of_le_of_ne (csInf_le hb hx) (fun h => hs (h ▸ hx))
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
        exact ⟨n, by linarith [hylt n]⟩
    · have hex : ∀ n : ℕ, ∃ y ∈ S, y ≤ -(n:ℝ) := by
        intro n; by_contra h; push Not at h
        exact hb ⟨-(n:ℝ), fun y hy => (h y hy).le⟩
      choose y hyS hyle using hex
      refine ⟨y, hyS, fun x _ => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (-x)
      exact ⟨n, by linarith [hyle n]⟩
  obtain ⟨y, hyS, hyx⟩ := hy
  let l : ℕ → ℝ := fun n => Nat.rec (y 0) (fun k lk => min lk (y (k+1))) n
  have hl0 : l 0 = y 0 := rfl
  have hls : ∀ n, l (n+1) = min (l n) (y (n+1)) := fun n => rfl
  refine ⟨l, antitone_nat_of_succ_le fun n => by rw [hls]; exact min_le_left _ _, ?_, ?_⟩
  · intro n; induction n with
    | zero => rw [hl0]; exact hyS 0
    | succ k ih => rw [hls]; rcases min_choice (l k) (y (k+1)) with h | h <;> rw [h]
                   · exact ih
                   · exact hyS _
  · intro x hx
    obtain ⟨n, hn⟩ := hyx x hx
    refine ⟨n, le_trans ?_ hn⟩
    cases n with
    | zero => rw [hl0]
    | succ k => rw [hls]; exact min_le_right _ _


variable (E : Env) (hE : E.Standing)
include hE

lemma vt_bdd : ∃ C, 0 ≤ C ∧ ∀ l ∈ E.Λ, ∀ x, |stateSpace.indicator (fun θ => E.v θ l) x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := Cv_spec E hE
  exact ⟨C, hC0, fun l hl => ind_bdd hC0 fun θ hθ => hC θ hθ l hl⟩

lemma vt_mono {l l' : ℝ} (hl : l ∈ E.Λ) (hl' : l' ∈ E.Λ) (hle : l ≤ l') (x : ℝ) :
    stateSpace.indicator (fun θ => E.v θ l) x ≤ stateSpace.indicator (fun θ => E.v θ l') x := by
  by_cases hx : x ∈ stateSpace
  · simp only [indicator_of_mem hx]
    exact (hE.v_strictMono x hx).monotoneOn hl hl' hle
  · simp [indicator_of_notMem hx]

/-- the limiting constraint function for an acceptance set `S`. -/
lemma w_exists (S : Set ℝ) (hS : S ⊆ E.Λ) (hne : S.Nonempty) :
    ∃ w : ℝ → ℝ, Measurable w ∧ (∃ C, ∀ x, |w x| ≤ C) ∧
      (∀ l ∈ S, ∀ θ ∈ stateSpace, w θ ≤ E.v θ l) ∧
      ∀ ν : Measure ℝ, IsFiniteMeasure ν →
        (∀ l ∈ S, 0 ≤ ∫ x, stateSpace.indicator (fun θ => E.v θ l) x ∂ν) →
        0 ≤ ∫ x, w x ∂ν := by
  obtain ⟨C, hC0, hC⟩ := vt_bdd E hE
  obtain ⟨l, hanti, hlS, hlx⟩ := seq_exists S hne
  let vt : ℕ → ℝ → ℝ := fun n x => stateSpace.indicator (fun θ => E.v θ (l n)) x
  have hb : ∀ n x, |vt n x| ≤ C := fun n x => hC (l n) (hS (hlS n)) x
  have hbdd : ∀ x, BddBelow (range fun n => vt n x) :=
    fun x => ⟨-C, by rintro _ ⟨n, rfl⟩; linarith [(abs_le.mp (hb n x)).1]⟩
  have hvanti : ∀ x, Antitone fun n => vt n x := fun x a b hab =>
    vt_mono E hE (hS (hlS b)) (hS (hlS a)) (hanti hab) x
  refine ⟨fun x => ⨅ n, vt n x, ?_, ⟨C, fun x => ?_⟩, ?_, ?_⟩
  · exact Measurable.iInf fun n => (vl_meas E hE (l n)).indicator measurableSet_Icc
  · rw [abs_le]; constructor
    · exact le_ciInf fun n => (abs_le.mp (hb n x)).1
    · exact (ciInf_le (hbdd x) 0).trans (abs_le.mp (hb 0 x)).2
  · intro l' hl' θ hθ
    obtain ⟨n, hn⟩ := hlx l' hl'
    calc (⨅ n, vt n θ) ≤ vt n θ := ciInf_le (hbdd θ) n
      _ = E.v θ (l n) := by simp only [vt, indicator_of_mem hθ]
      _ ≤ E.v θ l' := (hE.v_strictMono θ hθ).monotoneOn (hS (hlS n)) (hS hl') hn
  · intro ν _ hν
    have hlim : Tendsto (fun n => ∫ x, vt n x ∂ν) atTop (𝓝 (∫ x, (⨅ n, vt n x) ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => C)
      · exact fun n => ((vl_meas E hE (l n)).indicator measurableSet_Icc).aestronglyMeasurable
      · exact integrable_const C
      · intro n; exact ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb n x
      · exact ae_of_all _ fun x => tendsto_atTop_ciInf (hvanti x) (hbdd x)
    exact ge_of_tendsto' hlim fun n => hν (l n) (hlS n)

lemma G_atom' (x : ℝ) : E.G.restrict stateSpace {x} = 0 := by
  rw [Measure.restrict_apply (measurableSet_singleton x)]
  exact measure_mono_null inter_subset_left (hE.G_density (Real.volume_singleton))

lemma intOn_bdd {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ θ ∈ stateSpace, |φ θ| ≤ C)
    {R : Set ℝ} (hR : MeasurableSet R) (hRs : R ⊆ stateSpace) : IntegrableOn φ R E.G := by
  have := hE.G_prob
  refine Integrable.of_bound hφ.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hR] with θ hθ
  rw [Real.norm_eq_abs]; exact hC θ (hRs hθ)

/-- From a sub-measure of the prior to a set (Neyman–Pearson domination). -/
lemma nu_to_set {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≤ E.G) {g : ℝ → ℝ}
    (hg : Measurable g) {Cg : ℝ} (hgb : ∀ x, |g x| ≤ Cg) :
    ∃ R, MeasurableSet R ∧ R ⊆ stateSpace ∧
      ∫ x, stateSpace.indicator E.u x ∂ν ≤ ∫ x in R, E.u x ∂E.G ∧
      ∫ x, g x ∂ν ≤ ∫ x in R, g x ∂E.G := by
  have := hE.G_prob
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  set μ := E.G.restrict stateSpace
  have hΘ : MeasurableSet stateSpace := measurableSet_Icc
  have hνΘ : ν stateSpaceᶜ = 0 :=
    le_antisymm ((Measure.le_iff'.mp hν _).trans hE.G_supp.le) zero_le
  have hνμ : ν ≤ μ := by
    have : ν.restrict stateSpace = ν := Measure.restrict_eq_self_of_ae_mem (by
      rw [ae_iff]; exact hνΘ)
    rw [← this]; exact Measure.restrict_mono subset_rfl hν
  set f := stateSpace.indicator E.u
  have hf : Measurable f := hE.u_meas.indicator hΘ
  have hfb : ∀ x, |f x| ≤ Cu := ind_bdd hCu0 hCu
  set g' := stateSpace.indicator g
  have hg' : Measurable g' := hg.indicator hΘ
  have hg'b : ∀ x, |g' x| ≤ Cg := fun x => by
    by_cases hx : x ∈ stateSpace
    · simp only [g', indicator_of_mem hx]; exact hgb x
    · simp only [g', indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (hgb x)
  have hgg' : ∫ x, g x ∂ν = ∫ x, g' x ∂ν := by
    apply integral_congr_ae
    filter_upwards [(show ∀ᵐ x ∂ν, x ∈ stateSpace by rw [ae_iff]; exact hνΘ)] with x hx
    simp [g', indicator_of_mem hx]
  have ibdd : ∀ {m : Measure ℝ} [IsFiniteMeasure m] {h : ℝ → ℝ} (_ : Measurable h) {C : ℝ}
      (_ : ∀ x, |h x| ≤ C), Integrable h m := fun {m} _ {h} hh {C} hb =>
    Integrable.of_bound hh.aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  have h1 : ∀ c, 0 ≤ c → (∫ x, f x ∂ν) + c * (∫ x, g x ∂ν) ≤
      ∫ x, max (f x + c * g' x) 0 ∂μ := by
    intro c _
    have hfi := ibdd (m := ν) hf hfb
    have hgi := ibdd (m := ν) hg' hg'b
    have hpi : Integrable (fun x => max (f x + c * g' x) 0) ν := (hfi.add (hgi.const_mul c)).pos_part
    have hpμ : Integrable (fun x => max (f x + c * g' x) 0) μ :=
      ((ibdd (m := μ) hf hfb).add ((ibdd (m := μ) hg' hg'b).const_mul c)).pos_part
    rw [hgg', ← integral_const_mul, ← integral_add hfi (hgi.const_mul c)]
    calc ∫ x, (f x + c * g' x) ∂ν ≤ ∫ x, max (f x + c * g' x) 0 ∂ν :=
          integral_mono (hfi.add (hgi.const_mul c)) hpi fun x => le_max_left _ _
      _ ≤ ∫ x, max (f x + c * g' x) 0 ∂μ :=
          integral_mono_measure hνμ (ae_of_all _ fun x => le_max_right _ _) hpμ
  have h2 : ∫ x, g x ∂ν ≤ ∫ x, max (g' x) 0 ∂μ := by
    rw [hgg']
    calc ∫ x, g' x ∂ν ≤ ∫ x, max (g' x) 0 ∂ν :=
          integral_mono (ibdd hg' hg'b) (ibdd hg' hg'b).pos_part fun x => le_max_left _ _
      _ ≤ ∫ x, max (g' x) 0 ∂μ :=
          integral_mono_measure hνμ (ae_of_all _ fun x => le_max_right _ _)
            (ibdd (m := μ) hg' hg'b).pos_part
  have hsupp : μ (Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl]; simp [stateSpace]
  obtain ⟨R0, hR0, hRf, hRg⟩ := UCNP.np_domination (G_atom' E hE) hsupp
    (ibdd (m := μ) hf hfb) (ibdd (m := μ) hg' hg'b) hf hg' h1 h2
  refine ⟨R0 ∩ stateSpace, hR0.inter hΘ, inter_subset_right, ?_, ?_⟩
  · refine hRf.trans (le_of_eq ?_)
    rw [Measure.restrict_restrict hR0]
    apply setIntegral_congr_fun (hR0.inter hΘ)
    intro x hx; simp [f, indicator_of_mem hx.2]
  · refine hRg.trans (le_of_eq ?_)
    rw [Measure.restrict_restrict hR0]
    apply setIntegral_congr_fun (hR0.inter hΘ)
    intro x hx; simp [g', indicator_of_mem hx.2]


lemma int_Θ_ind : ∫ x in stateSpace, E.u x ∂E.G = ∫ x, stateSpace.indicator E.u x ∂E.G :=
  (integral_indicator measurableSet_Icc).symm

/-- from a sub-measure with an acceptance set to a feasible proposal set. -/
lemma measure_to_set {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≤ E.G) (S : Set ℝ)
    (hS : S ⊆ E.Λ) (hne : S.Nonempty)
    (hSν : ∀ l ∈ S, 0 ≤ ∫ x, stateSpace.indicator (fun θ => E.v θ l) x ∂ν)
    (ha0 : 0 ≤ ∫ x, stateSpace.indicator E.u x ∂ν)
    (haΘ : ∫ x in stateSpace, E.u x ∂E.G ≤ ∫ x, stateSpace.indicator E.u x ∂ν) :
    ∃ R, E.PStarFeasible R ∧
      (∫ x, stateSpace.indicator E.u x ∂ν) * E.F.real S ≤ E.J R := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨w, hwm, ⟨Cw, hCw⟩, hwv, hwν⟩ := w_exists E hE S hS hne
  obtain ⟨R, hR, hRs, hRu, hRw⟩ := nu_to_set E hE hν hwm hCw
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  obtain ⟨Cv, hCv0, hCv⟩ := Cv_spec E hE
  have hw0 := hwν ν inferInstance hSν
  have hacc : S ⊆ {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R, E.v θ l ∂E.G} := by
    intro l hl
    refine ⟨hS hl, le_trans (hw0.trans hRw) ?_⟩
    apply setIntegral_mono_on
      (Integrable.of_bound hwm.aestronglyMeasurable Cw (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]; exact hCw x))
      (intOn_bdd E hE (vl_meas E hE l) (fun θ hθ => hCv θ hθ l (hS hl)) hR hRs) hR
    intro θ hθ; exact hwv l hl θ (hRs hθ)
  refine ⟨R, ⟨hR, hRs, fun _ => ?_⟩, ?_⟩
  · rw [setIntegral_sdiff hR (intOn_bdd E hE hE.u_meas hCu
      (show MeasurableSet stateSpace from measurableSet_Icc) subset_rfl) hRs]
    linarith
  · unfold Env.J
    exact mul_le_mul hRu (measureReal_mono hacc (measure_ne_top _ _)) measureReal_nonneg
      (ha0.trans hRu)

/-- every feasible outcome is dominated by a feasible proposal set. -/
theorem t2_bound (τ : Measure Posterior) (P : Set Posterior) (h : E.IsFeasibleOutcome τ P) :
    ∃ R, E.PStarFeasible R ∧ E.value τ P ≤ E.J R := by
  obtain ⟨hτ, hP, htr⟩ := h
  have := hτ.1
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  have hut : Measurable (stateSpace.indicator E.u) := hE.u_meas.indicator measurableSet_Icc
  have hutb : ∀ x, |stateSpace.indicator E.u x| ≤ Cu := ind_bdd hCu0 hCu
  set mt : Posterior → ℝ := fun ψ => ∫ x, stateSpace.indicator E.u x ∂(ψ : Measure ℝ) with hmt_def
  have hmt : Measurable mt := meas_int hut hutb
  have hmti : Integrable mt τ := Integrable.of_bound hmt.aestronglyMeasurable Cu
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact int_abs_le ψ hutb)
  have hΘc : MeasurableSet (stateSpaceᶜ : Set ℝ) := measurableSet_Icc.compl
  set A : Set Posterior := P ∩ {ψ | 0 < mt ψ} ∩ {ψ : Posterior | (ψ : Measure ℝ) stateSpaceᶜ = 0}
    with hA_def
  have hA : MeasurableSet A := (hP.inter (measurableSet_lt measurable_const hmt)).inter
    (meas_eval hΘc (measurableSet_singleton 0))
  have hm_eq : ∀ ψ : Posterior, (ψ : Measure ℝ) stateSpaceᶜ = 0 → meanPayoff E.u ψ = mt ψ :=
    fun ψ hψ => int_ind ψ hψ E.u
  have hgood : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ ∧ (ψ : Measure ℝ) stateSpaceᶜ = 0 :=
    (realizable_ae τ).and (ae_post_Θ hτ hE.G_supp)
  have hoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A →
      onPath (meanPayoff E.u) (acceptProb E) P ψ = 0 := by
    intro ψ hR hΘ hnA
    apply off_A E htr hR
    intro hPψ; rw [hm_eq ψ hΘ]; by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
  have hJ0 : E.J ∅ = 0 := by simp [Env.J]
  have hF0 : E.PStarFeasible ∅ := ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
  by_cases hmain : ∃ ψs ∈ A, ψs ∈ realizable τ ∧ 0 < acceptProb E ψs ∧ τ A ≠ 0
  swap
  · refine ⟨∅, hF0, ?_⟩
    rw [hJ0]
    have : E.value τ P = 0 := by
      unfold Env.value valueWith
      by_cases hτA : τ A = 0
      · apply integral_eq_zero_of_ae
        have hAc : ∀ᵐ ψ ∂τ, ψ ∉ A := measure_eq_zero_iff_ae_notMem.mp hτA
        filter_upwards [hgood, hAc] with ψ hg hnA
        exact hoff ψ hg.1 hg.2 hnA
      · apply integral_eq_zero_of_ae
        filter_upwards [hgood] with ψ hg
        by_cases hψA : ψ ∈ A
        · have hq0 : acceptProb E ψ = 0 := by
            by_contra hq
            exact hmain ⟨ψ, hψA, hg.1, lt_of_le_of_ne (q_nonneg E ψ) (Ne.symm hq), hτA⟩
          simp [onPath, indicator_of_mem hψA.1.1, hq0]
        · exact hoff ψ hg.1 hg.2 hψA
    rw [this]
  obtain ⟨ψs, hψsA, hψsR, hqs, hτA⟩ := hmain
  have hqc : ∀ ψ ∈ A, ψ ∈ realizable τ → acceptProb E ψ = acceptProb E ψs := by
    intro ψ hψA hψR
    have m1 : 0 < meanPayoff E.u ψ := by rw [hm_eq ψ hψA.2]; exact hψA.1.2
    have m2 : 0 < meanPayoff E.u ψs := by rw [hm_eq ψs hψsA.2]; exact hψsA.1.2
    exact le_antisymm (tr3 E htr hψsR hψsA.1.1 m2 hψR hψA.1.1)
      (tr3 E htr hψR hψA.1.1 m1 hψsR hψsA.1.1)
  have hmoff : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ A → mt ψ ≤ 0 := by
    intro ψ hR hΘ hnA
    by_cases hPψ : ψ ∈ P
    · by_contra hc; push Not at hc; exact hnA ⟨⟨hPψ, hc⟩, hΘ⟩
    · have := tr4 E htr hR hPψ hψsR hψsA.1.1
      rw [hm_eq ψ hΘ] at this
      by_contra hc; push Not at hc; nlinarith
  have hval : E.value τ P = acceptProb E ψs * ∫ ψ in A, mt ψ ∂τ := by
    unfold Env.value valueWith
    rw [← integral_const_mul, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [hgood] with ψ hg
    by_cases hψA : ψ ∈ A
    · rw [indicator_of_mem hψA]
      simp only [onPath, indicator_of_mem hψA.1.1]
      rw [hqc ψ hψA hg.1, hm_eq ψ hg.2]; ring
    · rw [indicator_of_notMem hψA]; exact hoff ψ hg.1 hg.2 hψA
  have hIA : 0 < ∫ ψ in A, mt ψ ∂τ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae _ hmti.integrableOn]
    · exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hτA)
        (measure_mono fun ψ hψ => ⟨hψ.1.2.ne', hψ⟩)
    · filter_upwards [ae_restrict_mem hA] with ψ hψ using hψ.1.2.le
  set L : Set ℝ := {l | l ∈ E.Λ ∧ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v l ψ} with hL_def
  have hL : acceptProb E ψs ≤ E.F.real L := by
    refine UCAcc.upset_mass (F := E.F) (L := L) hE.F_supp (fun l hl => hl.1)
      (fun l hl l' hl' hle => ⟨hl', fun ψ hψA hψR =>
        acc_up E hE ψ hψA.2 hl.1 hl' hle (hl.2 ψ hψA hψR)⟩)
      (measureReal_mono (fun l hl => hl.1) (measure_ne_top _ _)) ?_
    intro x hx
    have hxL : ¬ ∀ ψ ∈ A, ψ ∈ realizable τ → 0 ≤ agentGain E.v x ψ := fun h => hx.2 ⟨hx.1, h⟩
    push Not at hxL
    obtain ⟨ψ, hψA, hψR, hneg⟩ := hxL
    rw [← hqc ψ hψA hψR]
    refine measureReal_mono (fun l hl => ?_) (measure_ne_top _ _)
    by_contra hlx
    exact absurd (acc_up E hE ψ hψA.2 hl.1 hx.1 (not_lt.mp hlx) hl.2) (not_le.mpr hneg)
  have hLne : L.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hL; simp at hL; linarith
  have hν : pool τ A ≤ E.G := (pool_le τ A).trans (pool_eq_G hτ).le
  have ha : ∫ x, stateSpace.indicator E.u x ∂(pool τ A) = ∫ ψ in A, mt ψ ∂τ :=
    pool_int τ A hut hutb
  have hSν : ∀ l ∈ L, 0 ≤ ∫ x, stateSpace.indicator (fun θ => E.v θ l) x ∂(pool τ A) := by
    intro l hl
    obtain ⟨Cv, hCv0, hCv⟩ := Cv_spec E hE
    rw [pool_int τ A (h := stateSpace.indicator (fun θ => E.v θ l))
      ((vl_meas E hE l).indicator measurableSet_Icc) (ind_bdd hCv0 fun θ hθ => hCv θ hθ l hl.1)]
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA] with ψ hg hψA
    rw [← int_ind ψ hg.2]; exact hl.2 ψ hψA hg.1
  have haΘ : ∫ x in stateSpace, E.u x ∂E.G ≤ ∫ x, stateSpace.indicator E.u x ∂(pool τ A) := by
    rw [int_Θ_ind E hE, ha, ← pool_eq_G hτ, pool_int τ univ hut hutb, Measure.restrict_univ,
      ← integral_add_compl hA hmti]
    have : ∫ ψ in Aᶜ, mt ψ ∂τ ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [ae_restrict_of_ae hgood, ae_restrict_mem hA.compl] with ψ hg hψ
      exact hmoff ψ hg.1 hg.2 hψ
    linarith
  obtain ⟨R, hRf, hRJ⟩ := measure_to_set E hE hν L (fun l hl => hl.1) hLne hSν
    (ha ▸ hIA.le) haΘ
  refine ⟨R, hRf, ?_⟩
  rw [ha] at hRJ
  rw [hval]
  calc acceptProb E ψs * ∫ ψ in A, mt ψ ∂τ ≤ E.F.real L * ∫ ψ in A, mt ψ ∂τ :=
        mul_le_mul_of_nonneg_right hL hIA.le
    _ = (∫ ψ in A, mt ψ ∂τ) * E.F.real L := by ring
    _ ≤ E.J R := hRJ


omit hE in
lemma cp_coe (G : Measure ℝ) [IsProbabilityMeasure G] {A : Set ℝ} (h : G A ≠ 0) :
    (condPost G A : Measure ℝ) = (G A)⁻¹ • G.restrict A := by
  simp [condPost, h, ProbabilityTheory.cond]

omit hE in
lemma cp_real (G : Measure ℝ) [IsProbabilityMeasure G] (A : Set ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) : G.real A * (condPost G A : Measure ℝ).real B = G.real (B ∩ A) := by
  by_cases h : G A = 0
  · rw [measureReal_def, h, ENNReal.toReal_zero, zero_mul, measureReal_def,
      measure_mono_null inter_subset_right h, ENNReal.toReal_zero]
  · rw [cp_coe G h, measureReal_def, measureReal_def, Measure.smul_apply,
      Measure.restrict_apply hB, smul_eq_mul, ENNReal.toReal_mul, ← mul_assoc,
      ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel h (measure_ne_top _ _), ENNReal.toReal_one,
      one_mul, measureReal_def]

omit hE in
lemma cp_int (G : Measure ℝ) [IsProbabilityMeasure G] {A : Set ℝ} (h : G A ≠ 0) (f : ℝ → ℝ) :
    ∫ x, f x ∂(condPost G A : Measure ℝ) = (G.real A)⁻¹ * ∫ x in A, f x ∂G := by
  rw [cp_coe G h, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

lemma detTest_test {Θ₁ : Set ℝ} (hm : MeasurableSet Θ₁) (hs : Θ₁ ⊆ stateSpace) :
    IsTest E.G (detTest E.G Θ₁) := by
  have := hE.G_prob
  have hΘ : MeasurableSet stateSpace := measurableSet_Icc
  have hG1 : E.G stateSpace = 1 := (prob_compl_eq_zero_iff hΘ).mp hE.G_supp
  have hU : Θ₁ ∪ (stateSpace \ Θ₁) = stateSpace := union_diff_cancel hs
  refine ⟨⟨?_⟩, fun B hB => ?_⟩
  · simp only [detTest, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← measure_union disjoint_sdiff_right (hΘ.diff hm), hU, hG1]
  · unfold detTest
    rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      cp_real _ _ hB, cp_real _ _ hB, ← measureReal_union (disjoint_sdiff_right.mono
        inter_subset_right inter_subset_right) (hB.inter (hΘ.diff hm)), ← inter_union_distrib_left, hU]
    rw [measureReal_def, measureReal_def, measure_inter_conull hE.G_supp]


/-- the deterministic binary test of a (P*) solution is feasible with value `J`. -/
lemma detTest_outcome {Θ₁ : Set ℝ} (hsol : E.SolvesPStar Θ₁) :
    ∃ P ⊆ ({condPost E.G Θ₁} : Set Posterior),
      E.IsFeasibleOutcome (detTest E.G Θ₁) P ∧ E.value (detTest E.G Θ₁) P = E.J Θ₁ := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨⟨hm, hs, hic⟩, hopt⟩ := hsol
  have hT := detTest_test E hE hm hs
  have hΘ : MeasurableSet stateSpace := measurableSet_Icc
  set ψ1 := condPost E.G Θ₁
  set ψ0 := condPost E.G (stateSpace \ Θ₁)
  by_cases h1 : E.G Θ₁ = 0
  · refine ⟨∅, empty_subset _, ⟨hT, MeasurableSet.empty, ?_⟩, ?_⟩
    · intro ψ _ ψt _; simp [deviation, onPath]
    · have : ∫ x in Θ₁, E.u x ∂E.G = 0 := setIntegral_measure_zero _ h1
      simp [Env.value, valueWith, onPath, Env.J, this]
  have hJ0 : 0 ≤ E.J Θ₁ := by
    have := hopt ∅ ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
    simpa [Env.J] using this
  have hG1 : 0 < E.G.real Θ₁ := ENNReal.toReal_pos h1 (measure_ne_top _ _)
  have hm1 : meanPayoff E.u ψ1 = (E.G.real Θ₁)⁻¹ * ∫ x in Θ₁, E.u x ∂E.G := cp_int E.G h1 _
  have hq1 : acceptProb E ψ1 =
      E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
    unfold acceptProb agentGain
    congr 1; ext l
    simp only [mem_setOf_eq]
    rw [cp_int E.G h1]
    constructor
    · rintro ⟨hl, h⟩; exact ⟨hl, nonneg_of_mul_nonneg_right (by linarith) (inv_pos.mpr hG1)⟩
    · rintro ⟨hl, h⟩; exact ⟨hl, mul_nonneg (inv_nonneg.mpr hG1.le) h⟩
  have hJ : E.J Θ₁ = E.G.real Θ₁ * (meanPayoff E.u ψ1 * acceptProb E ψ1) := by
    rw [hm1, hq1, Env.J]; field_simp
  have hmq : 0 ≤ meanPayoff E.u ψ1 * acceptProb E ψ1 := by
    rw [hJ] at hJ0; exact nonneg_of_mul_nonneg_right (by linarith) hG1
  have hval : ∀ P : Set Posterior, P = {ψ1} →
      E.value (detTest E.G Θ₁) P = E.J Θ₁ := by
    intro P hP
    unfold Env.value valueWith detTest
    rw [two_int (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def, ← measureReal_def,
      hJ, hP]
    have : E.G.real (stateSpace \ Θ₁) * onPath (meanPayoff E.u) (acceptProb E) {ψ1} ψ0 = 0 := by
      by_cases h0 : E.G (stateSpace \ Θ₁) = 0
      · rw [measureReal_def, h0]; simp
      · have hne : ψ0 ≠ ψ1 := by
          intro he
          have e1 : (ψ1 : Measure ℝ) Θ₁ = 1 := by
            rw [cp_coe E.G h1, Measure.smul_apply, Measure.restrict_apply hm, inter_self,
              smul_eq_mul, ENNReal.inv_mul_cancel h1 (measure_ne_top _ _)]
          have e0 : (ψ0 : Measure ℝ) Θ₁ = 0 := by
            rw [cp_coe E.G h0, Measure.smul_apply, Measure.restrict_apply hm]
            simp
          rw [he] at e0; rw [e0] at e1; exact zero_ne_one e1
        simp [onPath, hne]
    rw [this, add_zero]
    congr 1
    exact indicator_of_mem (mem_singleton_iff.mpr rfl) _
  refine ⟨{ψ1}, subset_rfl, ⟨hT, measurableSet_singleton _, ?_⟩, hval _ rfl⟩
  intro ψ hψ ψt _
  have hsupp : ψ = ψ1 ∨ (E.G (stateSpace \ Θ₁) ≠ 0 ∧ ψ = ψ0) := by
    by_cases h0 : E.G (stateSpace \ Θ₁) = 0
    · have e : detTest E.G Θ₁ = E.G Θ₁ • Measure.dirac ψ1 + (0:ℝ≥0∞) • Measure.dirac ψ1 := by
        unfold detTest; rw [h0, zero_smul, zero_smul]
      rw [e] at hψ
      have := two_supp (E.G Θ₁) 0 ψ1 ψ1 hψ
      rw [insert_eq_of_mem (mem_singleton _)] at this
      exact Or.inl this
    · have := two_supp (E.G Θ₁) (E.G (stateSpace \ Θ₁)) ψ1 ψ0 hψ
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h0, h⟩
  have hind : ({ψ1} : Set Posterior).indicator (acceptProb E) ψt = acceptProb E ψ1 ∨
      ({ψ1} : Set Posterior).indicator (acceptProb E) ψt = 0 := by
    by_cases ht : ψt = ψ1
    · left; rw [ht, indicator_of_mem (mem_singleton _)]
    · right; rw [indicator_of_notMem (show ψt ∉ ({ψ1} : Set Posterior) from ht)]
  rcases hsupp with h | ⟨h0, h⟩
  · rw [h]
    simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ1)]
    rcases hind with e | e <;> rw [e]
    · exact max_le hmq le_rfl
    · simp [hmq]
  · have hne : ψ0 ≠ ψ1 := by
      intro he
      have e1 : (ψ1 : Measure ℝ) Θ₁ = 1 := by
        rw [cp_coe E.G h1, Measure.smul_apply, Measure.restrict_apply hm, inter_self,
          smul_eq_mul, ENNReal.inv_mul_cancel h1 (measure_ne_top _ _)]
      have e0 : (ψ0 : Measure ℝ) Θ₁ = 0 := by
        rw [cp_coe E.G h0, Measure.smul_apply, Measure.restrict_apply hm]
        simp
      rw [he] at e0; rw [e0] at e1; exact zero_ne_one e1
    have hne' : Θ₁ ≠ ∅ := by intro he; rw [he] at h1; simp at h1
    have hm0 : meanPayoff E.u ψ0 ≤ 0 := by
      unfold meanPayoff
      rw [cp_int E.G h0]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg) (hic hne')
    rw [h]
    simp only [deviation, onPath, indicator_of_notMem (show ψ0 ∉ ({ψ1} : Set Posterior) from hne)]
    rcases hind with e | e <;> rw [e]
    · exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg hm0 (q_nonneg E _))
    · simp

theorem t2_ii (Θ₁ : Set ℝ) (hsol : E.SolvesPStar Θ₁) :
    ∃ P ⊆ ({condPost E.G Θ₁} : Set Posterior),
      E.IsOptimalOutcome (detTest E.G Θ₁) P ∧ E.value (detTest E.G Θ₁) P = E.J Θ₁ := by
  obtain ⟨P, hPs, hf, hv⟩ := detTest_outcome E hE hsol
  refine ⟨P, hPs, ⟨hf, fun τ' P' h' => ?_⟩, hv⟩
  obtain ⟨R, hR, hle⟩ := t2_bound E hE τ' P' h'
  rw [hv]; exact hle.trans (hsol.2 R hR)

end T2
end UnanimousConsent

open scoped NNReal
namespace UCKom

lemma clamp_lip (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  calc |max 0 (min 1 a) - max 0 (min 1 b)| = |max (min 1 a) 0 - max (min 1 b) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ |min 1 a - min 1 b| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |1 - 1| |a - b| := abs_min_sub_min_le_max _ _ _ _
    _ = |a - b| := by simp

/-- the convex set of measurable `[0,1]`-valued functions whose `φ`-integral lies in `I`. -/
lemma convex_K {G : Measure ℝ} [IsFiniteMeasure G] {φ : ℝ → ℝ} (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) {I : Set ℝ} (hI : Convex ℝ I) :
    Convex ℝ {h : ℝ → ℝ | Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ ∫ x, φ x * h x ∂G ∈ I} := by
  intro h1 hh1 h2 hh2 a b ha hb hab
  have ib : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      Integrable (fun x => φ x * h x) G := fun h hm hb =>
    Integrable.of_bound (hφ.mul hm).aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      have : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [(hb x).1], (hb x).2⟩
      nlinarith [abs_nonneg (φ x), abs_nonneg (h x), hC x])
  refine ⟨(hh1.1.const_smul a).add (hh2.1.const_smul b), fun x => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · nlinarith [(hh1.2.1 x).1, (hh2.2.1 x).1]
    · nlinarith [(hh1.2.1 x).2, (hh2.2.1 x).2]
  · have e : ∫ x, φ x * (a • h1 + b • h2) x ∂G =
        a * ∫ x, φ x * h1 x ∂G + b * ∫ x, φ x * h2 x ∂G := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add
        ((ib h1 hh1.1 hh1.2.1).const_mul a) ((ib h2 hh2.1 hh2.2.1).const_mul b)]
      congr 1; funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact hI hh1.2.2 hh2.2.2 ha hb hab

/-- **Komlós limit of indicators.** -/
theorem komlos_limit (G : Measure ℝ) [IsProbabilityMeasure G] (T : ℕ → Set ℝ)
    (hT : ∀ k, MeasurableSet (T k)) :
    ∃ ω : ℝ → ℝ, Measurable ω ∧ (∀ x, 0 ≤ ω x ∧ ω x ≤ 1) ∧
      ∀ φ : ℝ → ℝ, Measurable φ → ∀ C, (∀ x, |φ x| ≤ C) → ∀ I : Set ℝ, Convex ℝ I → IsClosed I →
        ∀ N : ℕ, (∀ k, N ≤ k → ∫ x in T k, φ x ∂G ∈ I) → ∫ x, ω x * φ x ∂G ∈ I := by
  set f : ℕ → ℝ → ℝ := fun k => (T k).indicator 1 with hf_def
  have hfm : ∀ k, Measurable (f k) := fun k => measurable_const.indicator (hT k)
  have hf01 : ∀ k x, 0 ≤ f k x ∧ f k x ≤ 1 := fun k x => by
    by_cases hx : x ∈ T k <;> simp [f, hx]
  have hUI : UniformIntegrable f 1 G := by
    refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun k => (hfm k).aestronglyMeasurable)
      fun ε hε => ⟨2, fun k => ?_⟩
    have : {x | (2 : ℝ≥0) ≤ ‖f k x‖₊}.indicator (f k) = 0 := by
      funext x
      simp only [indicator, mem_setOf_eq, Pi.zero_apply]
      split_ifs with h
      · exfalso
        have h1 : ‖f k x‖₊ ≤ 1 := by
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [(hf01 k x).1], (hf01 k x).2⟩
        have : (2 : ℝ≥0) ≤ 1 := h.trans h1
        norm_num at this
      · rfl
    rw [this]; simp
  obtain ⟨g, glim, hglim, hg, hconv⟩ := komlos_L1 hUI
  -- every `g n` is a measurable `[0,1]`-valued function
  have hgK : ∀ n, Measurable (g n) ∧ ∀ x, 0 ≤ g n x ∧ g n x ≤ 1 := by
    intro n
    have hsub : range (fun m => f (n + m)) ⊆
        {h : ℝ → ℝ | Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ ∫ x, (0:ℝ) * h x ∂G ∈ univ} := by
      rintro _ ⟨m, rfl⟩; exact ⟨hfm _, hf01 _, mem_univ _⟩
    have := convexHull_min hsub (convex_K (G := G) measurable_const (C := 0) (by simp)
      convex_univ) (hg n)
    exact ⟨this.1, this.2.1⟩
  -- the clamped measurable version of the limit
  set ω0 := hglim.1.mk glim
  have hω0 : glim =ᵐ[G] ω0 := hglim.1.ae_eq_mk
  set ω : ℝ → ℝ := fun x => max 0 (min 1 (ω0 x))
  have hωm : Measurable ω :=
    measurable_const.max (measurable_const.min hglim.1.stronglyMeasurable_mk.measurable)
  have hω01 : ∀ x, 0 ≤ ω x ∧ ω x ≤ 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hconv' : Tendsto (fun n => eLpNorm (g n - ω) 1 G) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv
      (fun n => zero_le) (fun n => ?_)
    apply eLpNorm_mono_ae
    filter_upwards [hω0] with x hx
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [hx]
    have e : g n x = max 0 (min 1 (g n x)) := by
      rw [min_eq_right ((hgK n).2 x).2, max_eq_right ((hgK n).2 x).1]
    calc |g n x - ω x| = |max 0 (min 1 (g n x)) - max 0 (min 1 (ω0 x))| := by rw [← e]
      _ ≤ |g n x - ω0 x| := clamp_lip _ _
  refine ⟨ω, hωm, hω01, fun φ hφ C hC I hI hIc N hN => ?_⟩
  have ib : ∀ h : ℝ → ℝ, Measurable h → (∀ x, 0 ≤ h x ∧ h x ≤ 1) →
      Integrable (fun x => h x * φ x) G := fun h hm hb =>
    Integrable.of_bound (hm.mul hφ).aestronglyMeasurable C (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      have : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [(hb x).1], (hb x).2⟩
      nlinarith [abs_nonneg (φ x), abs_nonneg (h x), hC x])
  have hlim : Tendsto (fun n => ∫ x, g n x * φ x ∂G) atTop (𝓝 (∫ x, ω x * φ x ∂G)) := by
    apply tendsto_integral_of_L1 _ (ib ω hωm hω01).aestronglyMeasurable
      (Eventually.of_forall fun n => ib _ (hgK n).1 (hgK n).2)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ENNReal.ofReal C * eLpNorm (g n - ω) 1 G) ?_ (fun n => zero_le) (fun n => ?_)
    · simpa using ENNReal.Tendsto.const_mul hconv' (Or.inr ENNReal.ofReal_ne_top)
    · show ∫⁻ x, ‖g n x * φ x - ω x * φ x‖ₑ ∂G ≤ ENNReal.ofReal C * eLpNorm (g n - ω) 1 G
      rw [eLpNorm_one_eq_lintegral_enorm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro x
      simp only [Pi.sub_apply]
      rw [← sub_mul, enorm_mul, mul_comm]
      gcongr
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hC x)
  apply hIc.mem_of_tendsto hlim
  filter_upwards [eventually_ge_atTop N] with n hn
  have hsub : range (fun m => f (n + m)) ⊆
      {h : ℝ → ℝ | Measurable h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ ∫ x, φ x * h x ∂G ∈ I} := by
    rintro _ ⟨m, rfl⟩
    refine ⟨hfm _, hf01 _, ?_⟩
    have e : ∫ x, φ x * f (n + m) x ∂G = ∫ x in T (n + m), φ x ∂G := by
      rw [← integral_indicator (hT _)]
      congr 1; funext x
      by_cases hx : x ∈ T (n + m) <;> simp [f, hx]
    rw [e]; exact hN _ (by omega)
  have := (convexHull_min hsub (convex_K hφ hC hI) (hg n)).2.2
  simpa [mul_comm] using this

end UCKom

namespace UnanimousConsent
namespace T2
open PostLib T1

lemma chain_lim (F : Measure ℝ) [IsFiniteMeasure F] (A : ℕ → Set ℝ)
    (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A ∨ Antitone A) :
    ∃ f, Tendsto (fun n => F.real (A n)) atTop (𝓝 f) ∧
      f ≤ F.real {x | ∃ N, ∀ k, N ≤ k → x ∈ A k} := by
  rcases hmono with hm | hm
  · refine ⟨F.real (⋃ n, A n), ?_, ?_⟩
    · have h := tendsto_measure_iUnion_atTop (μ := F) hm
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      obtain ⟨N, hN⟩ := mem_iUnion.mp hx
      exact ⟨N, fun k hk => hm hk hN⟩
  · refine ⟨F.real (⋂ n, A n), ?_, ?_⟩
    · have h := tendsto_measure_iInter_atTop (μ := F) (fun n => (hA n).nullMeasurableSet) hm
        ⟨0, measure_ne_top _ _⟩
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
    · apply measureReal_mono _ (measure_ne_top _ _)
      intro x hx
      exact ⟨0, fun k _ => mem_iInter.mp hx k⟩

variable (E : Env) (hE : E.Standing)
include hE

lemma ex_J_bound : ∃ C : ℝ, ∀ Θ₁, Θ₁ ⊆ stateSpace → E.J Θ₁ ≤ C := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨C, hC⟩ := hE.u_bdd
  refine ⟨C, fun Θ₁ hΘ₁ => ?_⟩
  have hn : ‖∫ θ in Θ₁, E.u θ ∂E.G‖ ≤ C * E.G.real Θ₁ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun θ hθ => by simpa [Real.norm_eq_abs] using hC θ (hΘ₁ hθ))
  have hC0 : 0 ≤ C := by
    obtain ⟨θ, hθ, _⟩ := hE.u_neg
    exact (abs_nonneg _).trans (hC θ hθ)
  have hG1 : E.G.real Θ₁ ≤ 1 := measureReal_le_one
  have hF0 : 0 ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := measureReal_nonneg
  have hF1 : E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ≤ 1 := measureReal_le_one
  unfold Env.J
  have h1 : (∫ θ in Θ₁, E.u θ ∂E.G) ≤ C := by
    have := (Real.norm_eq_abs _ ▸ hn)
    have := le_abs_self (∫ θ in Θ₁, E.u θ ∂E.G)
    nlinarith
  rcases le_total 0 (∫ θ in Θ₁, E.u θ ∂E.G) with h | h
  · nlinarith
  · nlinarith

lemma ex_bdd : BddAbove (E.J '' {Θ₁ | E.PStarFeasible Θ₁}) := by
  obtain ⟨C, hC⟩ := ex_J_bound E hE
  refine ⟨C, ?_⟩
  rintro _ ⟨Θ₁, hΘ₁, rfl⟩
  exact hC Θ₁ hΘ₁.2.1

lemma ex_acc_meas (Θ₁ : Set ℝ) :
    MeasurableSet {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
  have := hE.G_prob
  have hm : Measurable (fun l => ∫ θ in Θ₁, E.v θ l ∂E.G) :=
    (StronglyMeasurable.integral_prod_left (μ := E.G.restrict Θ₁)
      hE.v_meas.stronglyMeasurable).measurable
  exact hE.Λ_meas.inter (measurableSet_le measurable_const hm)

lemma ex_gain_mono (Θ₁ : Set ℝ) (hΘ : MeasurableSet Θ₁)
    (hsub : Θ₁ ⊆ stateSpace) {x y : ℝ} (hx : x ∈ E.Λ) (hy : y ∈ E.Λ) (hxy : x ≤ y) :
    ∫ θ in Θ₁, E.v θ x ∂E.G ≤ ∫ θ in Θ₁, E.v θ y ∂E.G := by
  have := hE.G_prob
  obtain ⟨C, hC⟩ := hE.v_bdd
  have hint : ∀ z ∈ E.Λ, IntegrableOn (fun θ => E.v θ z) Θ₁ E.G := by
    intro z hz
    refine IntegrableOn.of_bound (measure_lt_top _ _) ?_ C ?_
    · exact (hE.v_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · rw [ae_restrict_iff' hΘ]
      exact Filter.Eventually.of_forall fun θ hθ => by
        simpa [Real.norm_eq_abs] using hC θ (hsub hθ) z hz
  exact setIntegral_mono_on (hint x hx) (hint y hy) hΘ fun θ hθ =>
    (hE.v_strictMono θ (hsub hθ)).monotoneOn hx hy hxy

/-- acceptance sets of two proposal sets are nested. -/
lemma acc_total {R R' : Set ℝ} (hR : MeasurableSet R) (hRs : R ⊆ stateSpace)
    (hR' : MeasurableSet R') (hRs' : R' ⊆ stateSpace) :
    {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R, E.v θ l ∂E.G} ⊆ {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R', E.v θ l ∂E.G} ∨
    {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R', E.v θ l ∂E.G} ⊆ {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R, E.v θ l ∂E.G} := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨x, ⟨hxΛ, hx⟩, hx'⟩ := not_subset.mp h1
  obtain ⟨y, ⟨hyΛ, hy⟩, hy'⟩ := not_subset.mp h2
  simp only [mem_setOf_eq, not_and, not_le] at hx' hy'
  rcases le_total x y with hxy | hxy
  · have := ex_gain_mono E hE R hR hRs hxΛ hyΛ hxy
    exact absurd (hy' hyΛ) (not_lt.mpr (hx.trans this))
  · have := ex_gain_mono E hE R' hR' hRs' hyΛ hxΛ hxy
    exact absurd (hx' hxΛ) (not_lt.mpr (hy.trans this))

theorem t2_i : ∃ Θ₁, E.SolvesPStar Θ₁ := by
  have := hE.G_prob
  have := hE.F_prob
  set V := E.optValue with hV
  have hbdd := ex_bdd E hE
  have hle : ∀ R, E.PStarFeasible R → E.J R ≤ V := fun R hR => le_csSup hbdd ⟨R, hR, rfl⟩
  have hempty : E.PStarFeasible ∅ := ⟨MeasurableSet.empty, empty_subset _, fun h => absurd rfl h⟩
  by_cases hV0 : V ≤ 0
  · refine ⟨∅, hempty, fun R hR => ?_⟩
    have : E.J ∅ = 0 := by unfold Env.J; simp
    rw [this]; exact (hle R hR).trans hV0
  push Not at hV0
  -- a maximizing sequence
  have hex : ∀ n : ℕ, ∃ R, E.PStarFeasible R ∧ V - V / 2 * (1 / ((n:ℝ) + 1)) < E.J R := by
    intro n
    have hlt : V - V / 2 * (1 / ((n:ℝ) + 1)) < V := by
      have : 0 < V / 2 * (1 / ((n:ℝ) + 1)) := by positivity
      linarith
    obtain ⟨_, ⟨R, hR, rfl⟩, hJ⟩ := exists_lt_of_lt_csSup
      (Set.Nonempty.image _ ⟨∅, hempty⟩) hlt
    exact ⟨R, hR, hJ⟩
  choose R hRf hRJ using hex
  have hRm : ∀ n, MeasurableSet (R n) := fun n => (hRf n).1
  have hRs : ∀ n, R n ⊆ stateSpace := fun n => (hRf n).2.1
  set a : ℕ → ℝ := fun n => ∫ θ in R n, E.u θ ∂E.G with ha_def
  set A : ℕ → Set ℝ := fun n => {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in R n, E.v θ l ∂E.G} with hA_def
  have hJaf : ∀ n, E.J (R n) = a n * E.F.real (A n) := fun n => rfl
  have hJpos : ∀ n, 0 < E.J (R n) := by
    intro n
    have h1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have : V / 2 * (1 / ((n:ℝ) + 1)) ≤ V / 2 := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ V / 2)
      linarith
    linarith [hRJ n]
  have hapos : ∀ n, 0 < a n := by
    intro n
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h (measureReal_nonneg (μ := E.F) (s := A n))
    linarith [hJpos n, hJaf n]
  obtain ⟨Cu, hCu0, hCu⟩ := Cu_spec E hE
  have huΘ : IntegrableOn E.u stateSpace E.G :=
    intOn_bdd E hE hE.u_meas hCu (show MeasurableSet stateSpace from measurableSet_Icc) subset_rfl
  have haΘ : ∀ n, ∫ x in stateSpace, E.u x ∂E.G ≤ a n := by
    intro n
    have hne : R n ≠ ∅ := by
      intro h
      have : a n = 0 := by simp [ha_def, h]
      linarith [hapos n]
    have hic := (hRf n).2.2 hne
    rw [setIntegral_sdiff (hRm n) huΘ (hRs n)] at hic
    simp only [ha_def]; linarith
  have habdd : ∀ n, |a n| ≤ Cu := by
    intro n
    have hn : ‖∫ θ in R n, E.u θ ∂E.G‖ ≤ Cu * E.G.real (R n) :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
        (fun θ hθ => by simpa [Real.norm_eq_abs] using hCu θ (hRs n hθ))
    have hG1 : E.G.real (R n) ≤ 1 := measureReal_le_one
    rw [Real.norm_eq_abs] at hn
    calc |a n| ≤ Cu * E.G.real (R n) := hn
      _ ≤ Cu * 1 := mul_le_mul_of_nonneg_left hG1 hCu0
      _ = Cu := mul_one _
  have hJlim : Tendsto (fun n => E.J (R n)) atTop (𝓝 V) := by
    have hc : Tendsto (fun n : ℕ => V - V / 2 * (1 / ((n:ℝ) + 1))) atTop (𝓝 V) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (V / 2)).const_sub V
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hc tendsto_const_nhds
      (fun n => (hRJ n).le) (fun n => hle _ (hRf n))
  -- monotone subsequence of the acceptance sets
  obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (fun X Y : Set ℝ => X ⊆ Y) A
  have hmono1 : Monotone (fun n => A (g n)) ∨ Antitone (fun n => A (g n)) := by
    rcases hg with hg | hg
    · left; intro m n hmn
      rcases hmn.lt_or_eq with h | h
      · exact hg m n h
      · rw [h]
    · right; intro m n hmn
      rcases hmn.lt_or_eq with h | h
      · rcases acc_total E hE (hRm (g m)) (hRs (g m)) (hRm (g n)) (hRs (g n)) with h' | h'
        · exact absurd h' (hg m n h)
        · exact h'
      · rw [h]
  -- convergent subsequence of the proposal payoffs
  obtain ⟨astar, -, φ, hφ, haφ⟩ := tendsto_subseq_of_bounded (x := fun n => a (g n))
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨Cu, by
      rintro _ ⟨n, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact habdd (g n)⟩) (fun n => mem_range_self n)
  set ψ : ℕ → ℕ := fun k => g (φ k) with hψ_def
  have hψ : StrictMono ψ := g.strictMono.comp hφ
  have hmono : Monotone (fun k => A (ψ k)) ∨ Antitone (fun k => A (ψ k)) := by
    rcases hmono1 with h | h
    · exact Or.inl (h.comp hφ.monotone)
    · exact Or.inr (h.comp_monotone hφ.monotone)
  obtain ⟨fstar, hflim, hfS⟩ := chain_lim E.F (fun k => A (ψ k))
    (fun k => ex_acc_meas E hE (R (ψ k))) hmono
  have haψ : Tendsto (fun k => a (ψ k)) atTop (𝓝 astar) := haφ
  have hVeq : V = astar * fstar := by
    have h1 : Tendsto (fun k => E.J (R (ψ k))) atTop (𝓝 V) := hJlim.comp hψ.tendsto_atTop
    have h2 : Tendsto (fun k => E.J (R (ψ k))) atTop (𝓝 (astar * fstar)) := by
      simp only [hJaf]; exact haψ.mul hflim
    exact tendsto_nhds_unique h1 h2
  have hastar0 : 0 ≤ astar := ge_of_tendsto' haψ fun k => (hapos _).le
  have hastarΘ : ∫ x in stateSpace, E.u x ∂E.G ≤ astar := ge_of_tendsto' haψ fun k => haΘ _
  have hfstar0 : 0 ≤ fstar := ge_of_tendsto' hflim fun k => measureReal_nonneg
  set S := {x | ∃ N, ∀ k, N ≤ k → x ∈ A (ψ k)} with hS_def
  have hSΛ : S ⊆ E.Λ := fun x ⟨N, hN⟩ => (hN N le_rfl).1
  have hSne : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have : fstar ≤ 0 := by rw [h] at hfS; simpa using hfS
    have : fstar = 0 := le_antisymm this hfstar0
    rw [this, mul_zero] at hVeq; linarith
  -- Komlós limit
  obtain ⟨ω, hωm, hω01, hωK⟩ := UCKom.komlos_limit E.G (fun k => R (ψ k)) (fun k => hRm _)
  set ν : Measure ℝ := E.G.withDensity (fun x => ((Real.toNNReal (ω x) : ℝ≥0) : ℝ≥0∞)) with hν_def
  have hνle : ν ≤ E.G := by
    rw [Measure.le_iff]
    intro s hs
    rw [hν_def, withDensity_apply _ hs]
    calc ∫⁻ x in s, ((Real.toNNReal (ω x) : ℝ≥0) : ℝ≥0∞) ∂E.G ≤ ∫⁻ x in s, 1 ∂E.G := by
          apply lintegral_mono; intro x
          simp only [ENNReal.coe_le_one_iff]
          rw [Real.toNNReal_le_one]; exact (hω01 x).2
      _ = E.G s := by rw [setLIntegral_one]
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le E.G hνle
  have hνint : ∀ h : ℝ → ℝ, ∫ x, h x ∂ν = ∫ x, ω x * h x ∂E.G := by
    intro h
    rw [hν_def, integral_withDensity_eq_integral_smul (f := fun x => (ω x).toNNReal)
      hωm.real_toNNReal]
    congr 1; funext x
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hω01 x).1]
  set ut := stateSpace.indicator E.u with hut
  have hutm : Measurable ut := hE.u_meas.indicator measurableSet_Icc
  have hutb : ∀ x, |ut x| ≤ Cu := ind_bdd hCu0 hCu
  have hTu : ∀ k, ∫ x in R (ψ k), ut x ∂E.G = a (ψ k) := by
    intro k
    apply setIntegral_congr_fun (hRm _)
    intro x hx; exact indicator_of_mem (hRs _ hx) E.u
  have hX : astar ≤ ∫ x, ut x ∂ν := by
    rw [hνint]
    apply le_of_forall_lt
    intro c hc
    have hc' : (c + astar) / 2 < astar := by linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 haψ).1 _ hc')
    have := hωK ut hutm Cu hutb (Ici ((c + astar) / 2)) (convex_Ici _) isClosed_Ici N
      (fun k hk => by rw [hTu]; exact (hN k hk).le)
    rw [mem_Ici] at this
    linarith
  have hSν : ∀ l ∈ S, 0 ≤ ∫ x, stateSpace.indicator (fun θ => E.v θ l) x ∂ν := by
    rintro l ⟨N, hN⟩
    obtain ⟨Cv, hCv0, hCvb⟩ := vt_bdd E hE
    rw [hνint]
    have hlΛ := (hN N le_rfl).1
    have := hωK (stateSpace.indicator (fun θ => E.v θ l))
      ((vl_meas E hE l).indicator measurableSet_Icc) Cv (hCvb l hlΛ) (Ici 0) (convex_Ici 0)
      isClosed_Ici N (fun k hk => by
        rw [mem_Ici, setIntegral_congr_fun (hRm _)
          (fun x hx => indicator_of_mem (hRs _ hx) (fun θ => E.v θ l))]
        exact (hN k hk).2)
    exact this
  obtain ⟨Rst, hRf', hRJ'⟩ := measure_to_set E hE hνle S hSΛ hSne hSν (hastar0.trans hX)
    (hastarΘ.trans hX)
  refine ⟨Rst, hRf', fun R' hR' => ?_⟩
  calc E.J R' ≤ V := hle R' hR'
    _ = astar * fstar := hVeq
    _ ≤ (∫ x, stateSpace.indicator E.u x ∂ν) * E.F.real S :=
        mul_le_mul hX hfS hfstar0 (hastar0.trans hX)
    _ ≤ E.J Rst := hRJ'

end T2
end UnanimousConsent

namespace UnanimousConsent

lemma ae_mem_Θ (E : Env) (hE : E.Standing) : ∀ᵐ θ ∂E.G, θ ∈ stateSpace := by
  rw [ae_iff]; exact hE.G_supp

lemma integrable_of_bdd (E : Env) (hE : E.Standing) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ θ ∈ stateSpace, |f θ| ≤ C) : Integrable f E.G := by
  have := hE.G_prob
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Θ E hE] with θ hθ
  simpa [Real.norm_eq_abs] using hC θ hθ

lemma tail_eq_indicator (E : Env) (hE : E.Standing) (f : ℝ → ℝ) (t : ℝ) :
    ∫ θ in thresholdSet t, f θ ∂E.G = ∫ θ, (Ici t).indicator f θ ∂E.G := by
  rw [integral_indicator measurableSet_Ici]
  apply setIntegral_congr_set
  filter_upwards [ae_mem_Θ E hE] with θ hθ
  exact propext ⟨fun h => h.2, fun h => ⟨hθ, h⟩⟩

lemma cont_tail (E : Env) (hE : E.Standing) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ θ ∈ stateSpace, |f θ| ≤ C) :
    Continuous (fun t => ∫ θ in thresholdSet t, f θ ∂E.G) := by
  have := hE.G_prob
  simp_rw [tail_eq_indicator E hE f]
  rw [continuous_iff_continuousAt]
  intro t0
  apply continuousAt_of_dominated (bound := fun _ => C)
  · exact Eventually.of_forall fun t => (hf.indicator measurableSet_Ici).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    filter_upwards [ae_mem_Θ E hE] with θ hθ
    by_cases h : θ ∈ Ici t
    · simpa [indicator_of_mem h, Real.norm_eq_abs] using hC θ hθ
    · simp only [indicator_of_notMem h, norm_zero]
      exact (abs_nonneg _).trans (hC θ hθ)
  · exact integrable_const C
  · have hs : E.G {t0} = 0 := hE.G_density (Real.volume_singleton)
    have : ∀ᵐ θ ∂E.G, θ ≠ t0 := by
      rw [ae_iff]; simpa using hs
    filter_upwards [this] with θ hθ
    rcases lt_or_gt_of_ne hθ with h | h
    · -- θ < t0 : eventually t > θ, indicator = 0
      apply (continuousAt_const (y := (0:ℝ))).congr
      filter_upwards [Ioi_mem_nhds h] with t ht
      simp [indicator, not_le.mpr (show θ < t from ht)]
    · have e : (fun _ : ℝ => f θ) =ᶠ[𝓝 t0] fun t => (Ici t).indicator f θ := by
        filter_upwards [Iio_mem_nhds h] with t ht
        simp [indicator, (show t ≤ θ from le_of_lt ht)]
      exact continuousAt_const.congr e

lemma bathtub (E : Env) (hE : E.Standing) {Θ' : Set ℝ} (hm : MeasurableSet Θ')
    (hsub : Θ' ⊆ stateSpace) {t : ℝ} (ht : t ∈ stateSpace)
    (hmass : E.G.real (thresholdSet t) = E.G.real Θ') {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ θ ∈ stateSpace, |g θ| ≤ C) (hmono : MonotoneOn g stateSpace) :
    ∫ θ in Θ', g θ ∂E.G ≤ ∫ θ in thresholdSet t, g θ ∂E.G := by
  have := hE.G_prob
  have hi := integrable_of_bdd E hE hg hC
  have hT : MeasurableSet (thresholdSet t) := measurableSet_Icc.inter measurableSet_Ici
  have a1 := integral_inter_add_sdiff (s := thresholdSet t) hm hi.integrableOn
  have a2 := integral_inter_add_sdiff (s := Θ') hT hi.integrableOn
  rw [inter_comm Θ' (thresholdSet t)] at a2
  have h1 : g t * E.G.real (thresholdSet t \ Θ') ≤ ∫ θ in thresholdSet t \ Θ', g θ ∂E.G := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _) hi.integrableOn (hT.diff hm)
      fun θ hθ => hmono ht hθ.1.1 hθ.1.2
  have h2 : ∫ θ in Θ' \ thresholdSet t, g θ ∂E.G ≤ g t * E.G.real (Θ' \ thresholdSet t) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on hi.integrableOn (integrable_const _) (hm.diff hT) fun θ hθ => ?_
    have : θ < t := by
      by_contra h; exact hθ.2 ⟨hsub hθ.1, not_lt.mp h⟩
    exact hmono (hsub hθ.1) ht this.le
  have e1 := measureReal_inter_add_sdiff (μ := E.G) (s := thresholdSet t) hm
  have e2 := measureReal_inter_add_sdiff (μ := E.G) (s := Θ') hT
  rw [inter_comm Θ' (thresholdSet t)] at e2
  have : E.G.real (thresholdSet t \ Θ') = E.G.real (Θ' \ thresholdSet t) := by linarith
  rw [this] at h1
  linarith

lemma ivt_threshold (E : Env) (hE : E.Standing) (Θ' : Set ℝ) (hsub : Θ' ⊆ stateSpace) :
    ∃ t ∈ stateSpace, E.G.real (thresholdSet t) = E.G.real Θ' := by
  have := hE.G_prob
  have hc : Continuous (fun t => E.G.real (thresholdSet t)) := by
    have := cont_tail E hE (f := fun _ => (1:ℝ)) measurable_const (C := 1)
      (fun _ _ => by simp)
    simpa [setIntegral_const] using this
  have hΘ1 : E.G stateSpace = 1 := (prob_compl_eq_zero_iff measurableSet_Icc).mp hE.G_supp
  have hm1 : E.G.real (thresholdSet (-1)) = 1 := by
    have : thresholdSet (-1) = stateSpace := by
      ext x; simp only [thresholdSet, stateSpace, mem_inter_iff, mem_Icc, mem_Ici]; tauto
    rw [this, measureReal_def, hΘ1]; simp
  have hm2 : E.G.real (thresholdSet 1) = 0 := by
    have : thresholdSet 1 = {1} := by
      ext x; simp only [thresholdSet, stateSpace, mem_inter_iff, mem_Icc, mem_Ici,
        mem_singleton_iff]; constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; linarith
      · rintro rfl; norm_num
    rw [this, measureReal_def, hE.G_density (Real.volume_singleton)]; simp
  have hmem : E.G.real Θ' ∈ Icc (E.G.real (thresholdSet 1)) (E.G.real (thresholdSet (-1))) := by
    rw [hm1, hm2]; exact ⟨measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1) hc.continuousOn hmem
  exact ⟨t, ht, hteq⟩

/-- `J` is bounded above under the standing assumptions. -/
lemma J_le_bound_aux (E : Env) (hE : E.Standing) :
    ∃ C : ℝ, ∀ Θ₁, Θ₁ ⊆ stateSpace → E.J Θ₁ ≤ C := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨C, hC⟩ := hE.u_bdd
  refine ⟨C, fun Θ₁ hΘ₁ => ?_⟩
  have hn : ‖∫ θ in Θ₁, E.u θ ∂E.G‖ ≤ C * E.G.real Θ₁ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun θ hθ => by simpa [Real.norm_eq_abs] using hC θ (hΘ₁ hθ))
  have hC0 : 0 ≤ C := by
    obtain ⟨θ, hθ, _⟩ := hE.u_neg
    exact (abs_nonneg _).trans (hC θ hθ)
  have hG1 : E.G.real Θ₁ ≤ 1 := measureReal_le_one
  have hF0 : 0 ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := measureReal_nonneg
  have hF1 : E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ≤ 1 := measureReal_le_one
  unfold Env.J
  have h1 : (∫ θ in Θ₁, E.u θ ∂E.G) ≤ C := by
    have := (Real.norm_eq_abs _ ▸ hn)
    have := le_abs_self (∫ θ in Θ₁, E.u θ ∂E.G)
    nlinarith
  rcases le_total 0 (∫ θ in Θ₁, E.u θ ∂E.G) with h | h
  · nlinarith
  · nlinarith

lemma acc_meas_aux (E : Env) (hE : E.Standing) (Θ₁ : Set ℝ) :
    MeasurableSet {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := by
  have := hE.G_prob
  have hm : Measurable (fun l => ∫ θ in Θ₁, E.v θ l ∂E.G) :=
    (StronglyMeasurable.integral_prod_left (μ := E.G.restrict Θ₁)
      hE.v_meas.stronglyMeasurable).measurable
  exact hE.Λ_meas.inter (measurableSet_le measurable_const hm)

lemma thr_meas (t : ℝ) : MeasurableSet (thresholdSet t) := measurableSet_Icc.inter measurableSet_Ici
lemma thr_sub (t : ℝ) : thresholdSet t ⊆ stateSpace := inter_subset_left

lemma v_meas_l (E : Env) (hE : E.Standing) (l : ℝ) : Measurable (fun θ => E.v θ l) :=
  hE.v_meas.comp (measurable_id.prodMk measurable_const)

lemma compl_int (E : Env) (hE : E.Standing) {S : Set ℝ} (hm : MeasurableSet S)
    (hsub : S ⊆ stateSpace) :
    ∫ θ in stateSpace \ S, E.u θ ∂E.G = ∫ θ in stateSpace, E.u θ ∂E.G - ∫ θ in S, E.u θ ∂E.G := by
  obtain ⟨C, hC⟩ := hE.u_bdd
  exact setIntegral_sdiff hm (integrable_of_bdd E hE hE.u_meas hC).integrableOn hsub

end UnanimousConsent

namespace UnanimousConsent
namespace L2

variable {G : Measure ℝ} [IsProbabilityMeasure G]

lemma ae_Θ (hG : G stateSpaceᶜ = 0) : ∀ᵐ x ∂G, x ∈ stateSpace := by
  rw [ae_iff]; exact hG

lemma intg_sub (hG : G stateSpaceᶜ = 0) (c : ℝ) : Integrable (fun θ => θ - c) G := by
  refine Integrable.of_bound (measurable_id.sub measurable_const).aestronglyMeasurable (1 + |c|) ?_
  filter_upwards [ae_Θ hG] with θ hθ
  have h1 : |θ| ≤ 1 := abs_le.mpr hθ
  simp only [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by linarith)

lemma intg_id (hG : G stateSpaceᶜ = 0) : Integrable (fun θ : ℝ => θ) G := by
  simpa using intg_sub hG 0

/-- strict positivity of a set integral of a positive function on a set of positive mass. -/
lemma int_pos {S : Set ℝ} (hS : MeasurableSet S) (hpos : 0 < G S) {h : ℝ → ℝ}
    (hh : IntegrableOn h S G) (hp : ∀ x ∈ S, 0 < h x) : 0 < ∫ x in S, h x ∂G := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hh]
  · refine lt_of_lt_of_le hpos (measure_mono fun x hx => ⟨(hp x hx).ne', hx⟩)
  · filter_upwards [ae_restrict_mem hS] with x hx using (hp x hx).le

lemma int_nonneg {S : Set ℝ} (hS : MeasurableSet S) {h : ℝ → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ h x) : 0 ≤ ∫ x in S, h x ∂G :=
  setIntegral_nonneg hS hp

lemma int_sub_eq (hG : G stateSpaceᶜ = 0) (S : Set ℝ) (c : ℝ) :
    ∫ θ in S, (θ - c) ∂G = ∫ θ in S, θ ∂G - c * G.real S := by
  rw [integral_sub (intg_id hG).integrableOn (integrable_const c), setIntegral_const, smul_eq_mul]
  ring

/-- the exchange identity. -/
lemma exchange (hG : G stateSpaceᶜ = 0) {Θ₁ A : Set ℝ} (h1 : MeasurableSet Θ₁) (hA : MeasurableSet A)
    (c : ℝ) :
    ∫ θ in Θ₁, (θ - c) ∂G = ∫ θ in A, (θ - c) ∂G - ∫ θ in A \ Θ₁, (θ - c) ∂G
      + ∫ θ in Θ₁ \ A, (θ - c) ∂G := by
  have e1 := integral_inter_add_sdiff hA (intg_sub hG c).integrableOn (s := Θ₁) (μ := G)
  have e2 := integral_inter_add_sdiff h1 (intg_sub hG c).integrableOn (s := A) (μ := G)
  rw [inter_comm] at e2
  linarith


lemma int_le_c {S : Set ℝ} (hG : G stateSpaceᶜ = 0) (hS : MeasurableSet S) {c : ℝ}
    (h : ∀ x ∈ S, x ≤ c) : ∫ θ in S, θ ∂G ≤ c * G.real S := by
  have := setIntegral_mono_on (μ := G) (intg_id hG).integrableOn (integrable_const c).integrableOn hS h
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at this

lemma int_ge_c {S : Set ℝ} (hG : G stateSpaceᶜ = 0) (hS : MeasurableSet S) {c : ℝ}
    (h : ∀ x ∈ S, c ≤ x) : c * G.real S ≤ ∫ θ in S, θ ∂G := by
  have := setIntegral_mono_on (μ := G) (integrable_const c).integrableOn (intg_id hG).integrableOn hS h
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at this

lemma ae_inter (hG : G stateSpaceᶜ = 0) (S : Set ℝ) : (S ∩ stateSpace : Set ℝ) =ᵐ[G] S := by
  have h : (stateSpace : Set ℝ) =ᵐ[G] (univ : Set ℝ) := ae_eq_univ.mpr hG
  simpa using (EventuallyEq.rfl (f := S)).inter h

lemma cont_Ici [NullSingletonClass G] {h : ℝ → ℝ} (hh : Integrable h G) :
    Continuous (fun t => ∫ x in Ici t, h x ∂G) := by
  simp_rw [← integral_indicator measurableSet_Ici]
  rw [continuous_iff_continuousAt]
  intro t0
  apply continuousAt_of_dominated (bound := fun x => ‖h x‖)
  · exact Eventually.of_forall fun t => (hh.indicator measurableSet_Ici).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ici t
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · exact hh.norm
  · have : ∀ᵐ x ∂G, x ≠ t0 := by rw [ae_iff]; simp
    filter_upwards [this] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · have e : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        simp [indicator, not_le.mpr (show x < t from ht)]
      exact continuousAt_const.congr e
    · have e : (fun _ : ℝ => h x) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        simp [indicator, (show t ≤ x from le_of_lt ht)]
      exact continuousAt_const.congr e

section tails
variable [NullSingletonClass G] (hG : G stateSpaceᶜ = 0) (μ : ℝ)
include hG

lemma T_cont : Continuous (fun t => G.real (Ici t)) := by
  have := cont_Ici (G := G) (integrable_const (1:ℝ))
  simpa [setIntegral_const] using this

omit hG in
lemma T_anti : Antitone (fun t => G.real (Ici t)) :=
  fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)

lemma Φ_cont : Continuous (fun t => ∫ θ in Ici t, (θ - μ) ∂G) := cont_Ici (intg_sub hG μ)

lemma T_one : G.real (Ici (1:ℝ)) = 0 := by
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (measure_singleton (1:ℝ)) hG)
  by_cases h : x = 1
  · exact Or.inl h
  · exact Or.inr fun hx' => h (le_antisymm hx'.2 hx)

lemma Φ_one : ∫ θ in Ici (1:ℝ), (θ - μ) ∂G = 0 := by
  apply setIntegral_measure_zero
  exact (measureReal_eq_zero_iff).mp (T_one hG)

lemma Ico_int {x y : ℝ} (hxy : x ≤ y) :
    ∫ θ in Ico x y, (θ - μ) ∂G = ∫ θ in Ici x, (θ - μ) ∂G - ∫ θ in Ici y, (θ - μ) ∂G := by
  rw [← Ici_sdiff_Ici, setIntegral_sdiff measurableSet_Ici (intg_sub hG μ).integrableOn
    (Ici_subset_Ici.mpr hxy)]

omit hG in
lemma Ico_mass {x y : ℝ} (hxy : x ≤ y) :
    G.real (Ico x y) = G.real (Ici x) - G.real (Ici y) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.mpr hxy) measurableSet_Ici]

lemma lip_gen (hμ : μ ∈ stateSpace) {x y : ℝ} (hxy : x ≤ y) :
    |∫ θ in Ici x, (θ - μ) ∂G - ∫ θ in Ici y, (θ - μ) ∂G| ≤
      2 * (G.real (Ici x) - G.real (Ici y)) := by
  rw [← Ico_int hG μ hxy, ← Ico_mass hxy, ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
  filter_upwards [ae_restrict_of_ae (ae_Θ hG)] with θ hθ
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hθ.1, hθ.2, hμ.1, hμ.2]

end tails
end L2
end UnanimousConsent

namespace UnanimousConsent
namespace T4
open L2

section gen
variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] (hG : G stateSpaceᶜ = 0)

omit [NullSingletonClass G] in
/-- bathtub principle for the identity: the upper tail maximizes `∫ θ` among sets of equal mass. -/
lemma bath {S : Set ℝ} (hS : MeasurableSet S) (hG' : G stateSpaceᶜ = 0) {t : ℝ}
    (hmass : G.real (Ici t) = G.real S) : ∫ θ in S, θ ∂G ≤ ∫ θ in Ici t, θ ∂G := by
  have hi := intg_id hG'
  have hT : MeasurableSet (Ici t) := measurableSet_Ici
  have a1 := integral_inter_add_sdiff (s := Ici t) hS hi.integrableOn
  have a2 := integral_inter_add_sdiff (s := S) hT hi.integrableOn
  rw [inter_comm S (Ici t)] at a2
  have h1 : t * G.real (Ici t \ S) ≤ ∫ θ in Ici t \ S, θ ∂G :=
    int_ge_c hG' (hT.diff hS) fun θ hθ => hθ.1
  have h2 : ∫ θ in S \ Ici t, θ ∂G ≤ t * G.real (S \ Ici t) :=
    int_le_c hG' (hS.diff hT) fun θ hθ => (not_le.mp hθ.2).le
  have e1 := measureReal_inter_add_sdiff (μ := G) (s := Ici t) hS
  have e2 := measureReal_inter_add_sdiff (μ := G) (s := S) hT
  rw [inter_comm S (Ici t)] at e2
  have : G.real (Ici t \ S) = G.real (S \ Ici t) := by linarith
  rw [this] at h1
  linarith

include hG

lemma q_exists (r : ℝ) : ∃ t ∈ stateSpace, (r ∈ Icc (0:ℝ) 1 → G.real (Ici t) = r) := by
  by_cases hr : r ∈ Icc (0:ℝ) 1
  · have h1 : G.real (Ici (-1:ℝ)) = 1 := by
      have : G (Ici (-1:ℝ))ᶜ = 0 := measure_mono_null (fun x hx => fun hx' =>
        hx (show (-1:ℝ) ≤ x from hx'.1)) hG
      rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ici).mp this]; simp
    have hmem : r ∈ Icc (G.real (Ici (1:ℝ))) (G.real (Ici (-1:ℝ))) := by
      rw [h1, T_one hG]; exact hr
    obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' (by norm_num : (-1:ℝ) ≤ 1)
      (T_cont hG).continuousOn hmem
    exact ⟨t, ht, fun _ => hteq⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, fun h => absurd h hr⟩

lemma Iic_mass (x : ℝ) : G.real (Iic x) = 1 - G.real (Ici x) := by
  have h1 := measureReal_add_measureReal_compl (μ := G) (s := Iic x) measurableSet_Iic
  rw [compl_Iic, measureReal_def (s := Ioi x), measure_congr (Ioi_ae_eq_Ici (a := x)),
    ← measureReal_def, probReal_univ] at h1
  linarith

lemma Iic_int (x : ℝ) : ∫ θ in Iic x, θ ∂G = ∫ θ, θ ∂G - ∫ θ in Ici x, θ ∂G := by
  have h1 := integral_add_compl (μ := G) (s := Iic x) measurableSet_Iic (intg_id hG)
  rw [compl_Iic, setIntegral_congr_set (Ioi_ae_eq_Ici (a := x))] at h1
  linarith

/-- a tail set with prescribed mass `m < 1` and integral, between the two extreme tails. -/
lemma tail_exists {R : Set ℝ} (hR : MeasurableSet R) (hRs : R ⊆ stateSpace) (hm1 : G.real R < 1) :
    ∃ x y, x ∈ stateSpace ∧ y ∈ stateSpace ∧ x < y ∧
      G.real (Iic x ∪ Ici y) = G.real R ∧ ∫ θ in Iic x ∪ Ici y, θ ∂G = ∫ θ in R, θ ∂G := by
  set m := G.real R with hm_def
  have hm0 : 0 ≤ m := measureReal_nonneg
  choose q hqΘ hq using fun r => q_exists hG (G := G) r
  set K : ℝ → ℝ := fun r => ∫ θ in Ici (q r), (θ - 0) ∂G with hK
  have hK' : ∀ r, K r = ∫ θ in Ici (q r), θ ∂G := fun r => by simp [hK]
  have hlip : ∀ r ∈ Icc (0:ℝ) 1, ∀ r' ∈ Icc (0:ℝ) 1, |K r - K r'| ≤ 2 * |r - r'| := by
    intro r hr r' hr'
    have h0 : (0:ℝ) ∈ stateSpace := ⟨by norm_num, by norm_num⟩
    rcases le_total (q r) (q r') with h | h
    · have := lip_gen hG 0 h0 h
      rw [hq r hr, hq r' hr'] at this
      exact this.trans (by rw [abs_of_nonneg (by linarith [T_anti (G := G) h, hq r hr, hq r' hr'] :
        (0:ℝ) ≤ r - r')])
    · have := lip_gen hG 0 h0 h
      rw [hq r hr, hq r' hr', abs_sub_comm] at this
      exact this.trans (by rw [abs_sub_comm r r', abs_of_nonneg (by
        linarith [T_anti (G := G) h, hq r hr, hq r' hr'] : (0:ℝ) ≤ r' - r)])
  set H : ℝ → ℝ := fun s => K (m - s) - K (1 - s) with hH
  have hHc : ContinuousOn H (Icc 0 m) := by
    have : LipschitzOnWith 4 H (Icc 0 m) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs s' hs'
      simp only [Real.dist_eq, hH]
      have m1 : m - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have m2 : m - s' ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
      have m3 : 1 - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have m4 : 1 - s' ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
      have a1 := hlip _ m1 _ m2
      have a2 := hlip _ m3 _ m4
      have e1 : m - s - (m - s') = -(s - s') := by ring
      have e2 : 1 - s - (1 - s') = -(s - s') := by ring
      rw [e1, abs_neg] at a1; rw [e2, abs_neg] at a2
      calc |K (m - s) - K (1 - s) - (K (m - s') - K (1 - s'))|
          = |(K (m - s) - K (m - s')) - (K (1 - s) - K (1 - s'))| := by ring_nf
        _ ≤ |K (m - s) - K (m - s')| + |K (1 - s) - K (1 - s')| := abs_sub _ _
        _ ≤ ((4:ℝ≥0):ℝ) * |s - s'| := by push_cast; linarith
    exact this.continuousOn
  set E0 := ∫ θ, θ ∂G
  -- endpoint values
  have hK1 : K 1 = E0 := by
    rw [hK']
    have hq1 := hq 1 ⟨by norm_num, le_rfl⟩
    have hnull : G (Iio (q 1)) = 0 := by
      have h1 := measureReal_add_measureReal_compl (μ := G) (s := Ici (q 1)) measurableSet_Ici
      rw [hq1, probReal_univ, compl_Ici] at h1
      exact (measureReal_eq_zero_iff).mp (by linarith)
    have h2 := integral_add_compl (μ := G) (s := Ici (q 1)) measurableSet_Ici (intg_id hG)
    rw [compl_Ici, setIntegral_measure_zero _ hnull] at h2
    linarith
  have hK0 : K 0 = 0 := by
    rw [hK']
    exact setIntegral_measure_zero _ ((measureReal_eq_zero_iff).mp (hq 0 ⟨le_rfl, by norm_num⟩))
  have hmI : m ∈ Icc (0:ℝ) 1 := ⟨hm0, hm1.le⟩
  have hb1 : ∫ θ in R, θ ∂G ≤ K m := by
    rw [hK']; exact bath hR hG (hq m hmI)
  have hΘ1 : G.real stateSpace = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff (show MeasurableSet stateSpace from
      measurableSet_Icc)).mp hG]; simp
  have hΘint : ∫ θ in stateSpace, θ ∂G = E0 := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_Θ hG)]
  have hRc : G.real (stateSpace \ R) = 1 - m := by
    rw [measureReal_diff hRs hR, hΘ1]
  have hRci : ∫ θ in stateSpace \ R, θ ∂G = E0 - ∫ θ in R, θ ∂G := by
    rw [setIntegral_sdiff hR (intg_id hG).integrableOn hRs, hΘint]
  have hb2 : ∫ θ in stateSpace \ R, θ ∂G ≤ K (1 - m) := by
    rw [hK']; exact bath (measurableSet_Icc.diff hR) hG ((hq _ ⟨by linarith, by linarith⟩).trans hRc.symm)
  have hH0 : H 0 = K m - E0 := by simp only [hH, sub_zero, hK1]
  have hHm : H m = - K (1 - m) := by simp only [hH, sub_self, hK0, zero_sub]
  have hmem : ∫ θ in R, θ ∂G - E0 ∈ Icc (H m) (H 0) := by
    rw [hH0, hHm]; constructor <;> linarith
  obtain ⟨s, hs, hHs⟩ := intermediate_value_Icc' hm0 hHc hmem
  have hs1 : 1 - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hs2 : m - s ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  set x := q (1 - s)
  set y := q (m - s)
  have hx : G.real (Ici x) = 1 - s := hq _ hs1
  have hy : G.real (Ici y) = m - s := hq _ hs2
  have hxl : G.real (Iic x) = s := by rw [Iic_mass hG, hx]; ring
  have hxy : x < y := by
    by_contra h
    push Not at h
    have hu : Iic x ∪ Ici y = univ := by
      ext z; simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
      rcases le_total z x with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h.trans h')
    have := measureReal_union_le (μ := G) (Iic x) (Ici y)
    rw [hu, probReal_univ, hxl, hy] at this
    linarith
  have hdisj : Disjoint (Iic x) (Ici y) := by
    rw [Set.disjoint_left]; intro z hz hz'
    exact absurd (lt_of_le_of_lt (mem_Iic.mp hz) hxy) (not_lt.mpr (mem_Ici.mp hz'))
  refine ⟨x, y, hqΘ _, hqΘ _, hxy, ?_, ?_⟩
  · rw [measureReal_union hdisj measurableSet_Ici, hxl, hy]; ring
  · rw [setIntegral_union hdisj measurableSet_Ici (intg_id hG).integrableOn
      (intg_id hG).integrableOn, Iic_int hG, ← hK', ← hK']
    have : H s = K (m - s) - K (1 - s) := rfl
    linarith


/-- an interval with prescribed positive mass and integral. -/
lemma interval_exists' {R : Set ℝ} (hR : MeasurableSet R) (hRs : R ⊆ stateSpace)
    (hm0 : 0 < G.real R) :
    ∃ a b, a ∈ stateSpace ∧ b ∈ stateSpace ∧ a < b ∧
      G.real (Icc a b) = G.real R ∧ ∫ θ in Icc a b, θ ∂G = ∫ θ in R, θ ∂G := by
  have hΘ1 : G.real stateSpace = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff (show MeasurableSet stateSpace from
      measurableSet_Icc)).mp hG]; simp
  have hΘint : ∫ θ in stateSpace, θ ∂G = ∫ θ, θ ∂G := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_Θ hG)]
  have hRc : G.real (stateSpace \ R) = 1 - G.real R := by
    rw [measureReal_diff hRs hR, hΘ1]
  have hRci : ∫ θ in stateSpace \ R, θ ∂G = ∫ θ, θ ∂G - ∫ θ in R, θ ∂G := by
    rw [setIntegral_sdiff hR (intg_id hG).integrableOn hRs, hΘint]
  obtain ⟨x, y, hx, hy, hxy, hmass, hint⟩ := tail_exists hG ((show MeasurableSet stateSpace from measurableSet_Icc).diff hR)
    diff_subset (by rw [hRc]; linarith)
  have hc : (Iic x ∪ Ici y)ᶜ = Ioo x y := by
    rw [compl_union, compl_Iic, compl_Ici, Ioi_inter_Iio]
  have hS : MeasurableSet (Iic x ∪ Ici y) := measurableSet_Iic.union measurableSet_Ici
  refine ⟨x, y, hx, hy, hxy, ?_, ?_⟩
  · have h1 := measureReal_add_measureReal_compl (μ := G) hS
    rw [hc, probReal_univ, hmass, hRc] at h1
    rw [measureReal_def, ← measure_congr (Ioo_ae_eq_Icc (a := x) (b := y)), ← measureReal_def]
    linarith
  · have h1 := integral_add_compl (μ := G) hS (intg_id hG)
    rw [hc, hint, hRci] at h1
    rw [← setIntegral_congr_set (Ioo_ae_eq_Icc (a := x) (b := y))]
    linarith

/-- the chord comparison: equal mass and mean, and `φ` above an affine function on `T \ R` and
below it on `R \ T`. -/
lemma chord {R T : Set ℝ} (hR : MeasurableSet R) (hT : MeasurableSet T)
    (hmass : G.real T = G.real R) (hint : ∫ θ in T, θ ∂G = ∫ θ in R, θ ∂G) {φ : ℝ → ℝ}
    (hφ : Integrable φ G) (α β : ℝ) (h1 : ∀ θ ∈ T \ R, α + β * θ ≤ φ θ)
    (h2 : ∀ θ ∈ R \ T, φ θ ≤ α + β * θ) : ∫ θ in R, φ θ ∂G ≤ ∫ θ in T, φ θ ∂G := by
  have hℓ : Integrable (fun θ => α + β * θ) G :=
    (integrable_const α).add ((intg_id hG).const_mul β)
  have eℓ : ∀ S : Set ℝ, ∫ θ in S, (α + β * θ) ∂G = α * G.real S + β * ∫ θ in S, θ ∂G := by
    intro S
    rw [integral_add (integrable_const α) ((intg_id hG).integrableOn.const_mul β),
      setIntegral_const, integral_const_mul, smul_eq_mul, mul_comm (G.real S)]
  have a1 := integral_inter_add_sdiff (s := T) hR hφ.integrableOn
  have a2 := integral_inter_add_sdiff (s := R) hT hφ.integrableOn
  have b1 := integral_inter_add_sdiff (s := T) hR hℓ.integrableOn
  have b2 := integral_inter_add_sdiff (s := R) hT hℓ.integrableOn
  rw [inter_comm R T] at a2 b2
  have c1 : ∫ θ in T \ R, (α + β * θ) ∂G ≤ ∫ θ in T \ R, φ θ ∂G :=
    setIntegral_mono_on hℓ.integrableOn hφ.integrableOn (hT.diff hR) h1
  have c2 : ∫ θ in R \ T, φ θ ∂G ≤ ∫ θ in R \ T, (α + β * θ) ∂G :=
    setIntegral_mono_on hφ.integrableOn hℓ.integrableOn (hR.diff hT) h2
  have eT := eℓ T
  have eR := eℓ R
  rw [hmass, hint] at eT
  linarith

end gen


/-- the chord of a convex function lies above it on the chord's interval and below it outside. -/
lemma chord_pts {φ : ℝ → ℝ} (hφ : ConvexOn ℝ stateSpace φ) {a b : ℝ} (ha : a ∈ stateSpace)
    (hb : b ∈ stateSpace) (hab : a < b) : ∃ α β : ℝ,
      (∀ θ ∈ stateSpace, a ≤ θ → θ ≤ b → φ θ ≤ α + β * θ) ∧
      (∀ θ ∈ stateSpace, (θ ≤ a ∨ b ≤ θ) → α + β * θ ≤ φ θ) := by
  set β := (φ b - φ a) / (b - a)
  have hba : 0 < b - a := by linarith
  have hβ : β * (b - a) = φ b - φ a := div_mul_cancel₀ _ hba.ne'
  have key : ∀ θ, (b - a) * (φ a - β * a + β * θ) = (b - a) * φ a + (φ b - φ a) * (θ - a) := by
    intro θ; linear_combination (θ - a) * hβ
  refine ⟨φ a - β * a, β, fun θ hθ h1 h2 => ?_, fun θ hθ h => ?_⟩
  · refine le_of_mul_le_mul_left ?_ hba
    rw [key]
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · have := hφ.secant_mono_aux1 ha hb h1 h2
        nlinarith
      · subst h2; nlinarith
    · subst h1; nlinarith
  · refine le_of_mul_le_mul_left ?_ hba
    rw [key]
    rcases h with h | h
    · rcases h.lt_or_eq with h | h
      · have := hφ.secant_mono_aux1 hθ hb h hab
        nlinarith
      · subst h; nlinarith
    · rcases h.lt_or_eq with h | h
      · have := hφ.secant_mono_aux1 ha hθ hab h
        nlinarith
      · subst h; nlinarith

end T4
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open PostLib

section gen
variable {m q : Posterior → ℝ} {τ : Measure Posterior} {P : Set Posterior}
  (htr : IsTrustworthyWith m q τ P)
include htr

lemma gtr3 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∈ P) (hm : 0 < m ψ)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : q ψt ≤ q ψ := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_mem hP, indicator_of_mem hPt] at this
  exact le_of_mul_le_mul_left ((le_max_right _ _).trans this) hm

lemma gtr4 {ψ ψt : Posterior} (hR : ψ ∈ realizable τ) (hP : ψ ∉ P)
    (hRt : ψt ∈ realizable τ) (hPt : ψt ∈ P) : m ψ * q ψt ≤ 0 := by
  have := htr ψ hR ψt hRt
  simp only [deviation, onPath, indicator_of_notMem hP, indicator_of_mem hPt] at this
  exact (le_max_right _ _).trans this

end gen

/-- the posterior mean `∫ θ dψ` (computed on `Θ`). -/
noncomputable def mt (ψ : Posterior) : ℝ :=
  ∫ x, stateSpace.indicator (fun θ : ℝ => θ) x ∂(ψ : Measure ℝ)

lemma id_bdd (x : ℝ) : |stateSpace.indicator (fun θ : ℝ => θ) x| ≤ 1 :=
  T1.ind_bdd zero_le_one (fun θ hθ => abs_le.mpr hθ) x

lemma id_meas : Measurable (stateSpace.indicator (fun θ : ℝ => θ)) :=
  measurable_id.indicator measurableSet_Icc

lemma mt_meas : Measurable mt := meas_int id_meas id_bdd

lemma mt_bdd (ψ : Posterior) : |mt ψ| ≤ 1 := T1.int_abs_le ψ id_bdd

variable (E : Env) (hE : E.Standing) (h5 : E.IsSec5)

lemma m_eq (h5 : E.IsSec5) (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) :
    meanPayoff E.u ψ = mt ψ := by
  unfold meanPayoff mt
  rw [T1.int_ind ψ hψ E.u]
  congr 1; funext x
  by_cases hx : x ∈ stateSpace
  · rw [indicator_of_mem hx, indicator_of_mem hx, h5.1 x hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

lemma g_eq (h5 : E.IsSec5) (ψ : Posterior) (hψ : (ψ : Measure ℝ) stateSpaceᶜ = 0) {l : ℝ}
    (hl : l ∈ E.Λ) : agentGain E.v l ψ = l - mt ψ := by
  unfold agentGain mt
  have hae : ∀ᵐ x ∂(ψ : Measure ℝ), x ∈ stateSpace := by rw [ae_iff]; exact hψ
  rw [integral_congr_ae (g := fun x => l - stateSpace.indicator (fun θ : ℝ => θ) x) ?_]
  · rw [integral_sub (integrable_const _) (Integrable.of_bound id_meas.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact id_bdd x))]
    simp
  · filter_upwards [hae] with x hx
    rw [indicator_of_mem hx, h5.2.1 x hx l hl]

include hE in
/-- the barycenter: the average posterior mean of a test is the prior mean. -/
lemma bary {τ : Measure Posterior} (hτ : IsTest E.G τ) : ∫ ψ, mt ψ ∂τ = priorMean E.G := by
  have := hE.G_prob
  have := hτ.1
  have h1 := pool_int τ univ id_meas id_bdd
  rw [pool_eq_G hτ, Measure.restrict_univ] at h1
  unfold mt; rw [← h1]
  unfold priorMean
  apply integral_congr_ae
  have hae : ∀ᵐ x ∂E.G, x ∈ stateSpace := by rw [ae_iff]; exact hE.G_supp
  filter_upwards [hae] with x hx
  rw [indicator_of_mem hx]

include hE h5 in
/-- **Part (a), single type.** A pessimistic type `λ < E[θ]` never accepts under a trustworthy
outcome. -/
lemma no_launch {l : ℝ} (hl : l ∈ E.Λ) (hlm : l < priorMean E.G) {τ : Measure Posterior}
    {P : Set Posterior} (hτ : IsTest E.G τ)
    (htr : IsTrustworthyWith (meanPayoff E.u) (knownTypeAccept E l) τ P) :
    τ {ψ | ψ ∈ P ∧ 0 ≤ agentGain E.v l ψ} = 0 := by
  have := hE.G_prob
  have := hτ.1
  have hgood : ∀ᵐ ψ ∂τ, ψ ∈ realizable τ ∧ (ψ : Measure ℝ) stateSpaceᶜ = 0 :=
    (realizable_ae τ).and (ae_post_Θ hτ hE.G_supp)
  by_contra hS
  obtain ⟨ψs, ⟨hPs, hgs⟩, hRs, _⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS (ae_restrict_of_ae hgood)
  have hl0 : 0 < l := h5.2.2 l hl
  have hqs : knownTypeAccept E l ψs = 1 := by simp [knownTypeAccept, hgs]
  have hle : ∀ ψ, ψ ∈ realizable τ → (ψ : Measure ℝ) stateSpaceᶜ = 0 → mt ψ ≤ l := by
    intro ψ hR hΘ
    by_cases hP : ψ ∈ P
    · by_cases hm : 0 < meanPayoff E.u ψ
      · have := gtr3 htr hR hP hm hRs hPs
        rw [hqs] at this
        have hg : 0 ≤ agentGain E.v l ψ := by
          by_contra hc
          simp [knownTypeAccept, hc] at this; linarith
        rw [g_eq E h5 ψ hΘ hl] at hg; linarith
      · rw [m_eq E h5 ψ hΘ] at hm; push Not at hm; linarith
    · have := gtr4 htr hR hP hRs hPs
      rw [hqs, mul_one, m_eq E h5 ψ hΘ] at this; linarith
  have hint : Integrable mt τ := Integrable.of_bound mt_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact mt_bdd ψ)
  have : ∫ ψ, mt ψ ∂τ ≤ ∫ _ψ, l ∂τ :=
    integral_mono_ae hint (integrable_const _) (by
      filter_upwards [hgood] with ψ hg using hle ψ hg.1 hg.2)
  rw [bary E hE hτ] at this
  simp at this
  linarith

include hE h5 in
lemma pp_zero {l : ℝ} (hl : l ∈ E.Λ) (hlm : l < priorMean E.G) {M : Mechanism}
    (hM : M.IsAdmissible E) : M.principalPayoff E l = 0 := by
  obtain ⟨hτ, _, htr⟩ := hM.1 l hl
  have h0 := no_launch E hE h5 hl hlm hτ htr
  have hae := measure_eq_zero_iff_ae_notMem.mp h0
  unfold Mechanism.principalPayoff valueWith
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with ψ hψ
  simp only [onPath]
  by_cases hP : ψ ∈ M.P l
  · rw [indicator_of_mem hP]
    have : ¬ 0 ≤ agentGain E.v l ψ := fun h => hψ ⟨hP, h⟩
    simp [knownTypeAccept, this]
  · rw [indicator_of_notMem hP]; rfl

include hE in
lemma const_adm : (constMechanism (detTest E.G ∅) ∅).IsAdmissible E := by
  refine ⟨fun l _ => ⟨T2.detTest_test E hE MeasurableSet.empty (empty_subset _),
    MeasurableSet.empty, fun ψ _ ψt _ => by simp [deviation, onPath, constMechanism]⟩,
    fun l _ l' _ => by simp [Mechanism.agentPayoff, constMechanism], ?_⟩
  have : (constMechanism (detTest E.G ∅) ∅).principalPayoff E = fun _ => 0 := by
    funext l; simp [Mechanism.principalPayoff, constMechanism, valueWith, onPath]
  rw [this]; exact aestronglyMeasurable_const

lemma const_value : (constMechanism (detTest E.G ∅) ∅).value E = 0 := by
  simp [Mechanism.value, Mechanism.principalPayoff, constMechanism, valueWith, onPath]

include hE h5 in
theorem part_a (hF : E.F (Ici (priorMean E.G)) = 0) :
    (∀ M : Mechanism, M.IsAdmissible E →
        ∀ᵐ l ∂E.F, M.τ l {ψ | ψ ∈ M.P l ∧ 0 ≤ agentGain E.v l ψ} = 0) ∧
      (constMechanism (detTest E.G ∅) ∅).IsOptimal E := by
  have hΛ : ∀ᵐ l ∂E.F, l ∈ E.Λ := by rw [ae_iff]; exact hE.F_supp
  have hlt : ∀ᵐ l ∂E.F, l ∉ Ici (priorMean E.G) := measure_eq_zero_iff_ae_notMem.mp hF
  refine ⟨fun M hM => ?_, const_adm E hE, fun M hM => ?_⟩
  · filter_upwards [hΛ, hlt] with l hl hlm
    obtain ⟨hτ, _, htr⟩ := hM.1 l hl
    exact no_launch E hE h5 hl (not_le.mp hlm) hτ htr
  · rw [const_value]
    unfold Mechanism.value
    rw [integral_eq_zero_of_ae]
    filter_upwards [hΛ, hlt] with l hl hlm
    exact pp_zero E hE h5 hl (not_le.mp hlm) hM

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open L2

/-- a threshold with upper-tail mass `r` (when one exists). -/
noncomputable def tq (G : Measure ℝ) (r : ℝ) : ℝ :=
  open Classical in if h : ∃ t, G.real (Ici t) = r then h.choose else 0

/-- `V(r)`: the integral of `θ` over the upper tail of mass `r`. -/
noncomputable def Vf (G : Measure ℝ) (r : ℝ) : ℝ := ∫ θ in Ici (tq G r), θ ∂G

section V
variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] (hG : G stateSpaceᶜ = 0)
include hG

lemma tq_spec {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : G.real (Ici (tq G r)) = r := by
  have h : ∃ t, G.real (Ici t) = r := by
    obtain ⟨t, _, ht⟩ := T4.q_exists hG r; exact ⟨t, ht hr⟩
  rw [tq, dif_pos h]; exact h.choose_spec

lemma Ico_eq {x y : ℝ} (hxy : x ≤ y) :
    ∫ θ in Ico x y, θ ∂G = ∫ θ in Ici x, θ ∂G - ∫ θ in Ici y, θ ∂G := by
  rw [← Ici_sdiff_Ici, setIntegral_sdiff measurableSet_Ici (intg_id hG).integrableOn
    (Ici_subset_Ici.mpr hxy)]

lemma Ico_bdd {x y : ℝ} (hxy : x ≤ y) :
    |∫ θ in Ici x, θ ∂G - ∫ θ in Ici y, θ ∂G| ≤ G.real (Ici x) - G.real (Ici y) := by
  rw [← Ico_eq hG hxy, ← Ico_mass hxy, ← Real.norm_eq_abs]
  have := norm_setIntegral_le_of_norm_le_const_ae (μ := G) (s := Ico x y) (C := 1)
    (f := fun θ => θ) (measure_lt_top _ _) (by
      filter_upwards [ae_restrict_of_ae (ae_Θ hG)] with θ hθ
      rw [Real.norm_eq_abs]; exact abs_le.mpr hθ)
  simpa using this

lemma int_eq_of_mass {t t' : ℝ} (h : G.real (Ici t) = G.real (Ici t')) :
    ∫ θ in Ici t, θ ∂G = ∫ θ in Ici t', θ ∂G := by
  rcases le_total t t' with h1 | h1
  · have := Ico_bdd hG h1; rw [h, sub_self] at this
    have := abs_nonpos_iff.mp this; linarith
  · have := Ico_bdd hG h1; rw [h, sub_self] at this
    have := abs_nonpos_iff.mp this; linarith

lemma V_spec {r t : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (ht : G.real (Ici t) = r) :
    ∫ θ in Ici t, θ ∂G = Vf G r :=
  int_eq_of_mass hG (by rw [ht, tq_spec hG hr])

lemma V_lip {r r' : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hr' : r' ∈ Icc (0:ℝ) 1) :
    |Vf G r - Vf G r'| ≤ |r - r'| := by
  have h1 := tq_spec hG hr
  have h2 := tq_spec hG hr'
  unfold Vf
  rcases le_total (tq G r) (tq G r') with h | h
  · have := Ico_bdd hG h; rw [h1, h2] at this; exact this.trans (le_abs_self _)
  · have := Ico_bdd hG h; rw [h1, h2] at this
    rw [abs_sub_comm, abs_sub_comm r]; exact this.trans (le_abs_self _)

lemma V_cont : ContinuousOn (Vf G) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε, hε, fun a ha hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  exact (V_lip hG ha hb).trans_lt hab

lemma G_Ici_neg_one : G.real (Ici (-1:ℝ)) = 1 := by
  have : G (Ici (-1:ℝ))ᶜ = 0 := measure_mono_null (fun x hx => fun hx' =>
    hx (show (-1:ℝ) ≤ x from hx'.1)) hG
  rw [measureReal_def, (prob_compl_eq_zero_iff measurableSet_Ici).mp this]; simp

lemma V_zero : Vf G 0 = 0 := by
  unfold Vf
  apply setIntegral_measure_zero
  exact (measureReal_eq_zero_iff).mp (tq_spec hG ⟨le_rfl, zero_le_one⟩)

lemma V_one : Vf G 1 = priorMean G := by
  rw [← V_spec hG ⟨zero_le_one, le_rfl⟩ (G_Ici_neg_one hG), priorMean]
  rw [Measure.restrict_eq_self_of_ae_mem]
  filter_upwards [ae_Θ hG] with x hx using hx.1

lemma V_le_abs {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : |Vf G r| ≤ r := by
  have := V_lip hG hr ⟨le_rfl, zero_le_one⟩
  rwa [V_zero hG, sub_zero, sub_zero, abs_of_nonneg hr.1] at this

/-- the bathtub principle for a measure below `G`. -/
lemma bath_meas {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≤ G) :
    ∫ x, stateSpace.indicator (fun θ : ℝ => θ) x ∂ν ≤ Vf G (ν.real univ) := by
  have hr : ν.real univ ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, by
    calc ν.real univ ≤ G.real univ := by
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) (hν univ)
      _ = 1 := probReal_univ⟩
  set t := tq G (ν.real univ)
  have ht := tq_spec hG hr
  set h := stateSpace.indicator (fun θ : ℝ => θ)
  have hm : Measurable h := measurable_id.indicator measurableSet_Icc
  have hb : ∀ x, |h x| ≤ 1 := fun x => T1.ind_bdd zero_le_one (fun θ hθ => abs_le.mpr hθ) x
  set f : ℝ → ℝ := fun x => max (h x - t) 0
  have hfm : Measurable f := (hm.sub measurable_const).max measurable_const
  have hfb : ∀ x, ‖f x‖ ≤ 1 + |t| := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le _ (by positivity)
    have := (le_abs_self (h x)).trans (hb x)
    linarith [neg_abs_le t]
  have hfG : Integrable f G := Integrable.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hfb)
  have hfν : Integrable f ν := Integrable.of_bound hfm.aestronglyMeasurable _ (ae_of_all _ hfb)
  have hhν : Integrable h ν := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have e1 : ∫ x, h x ∂ν - t * ν.real univ ≤ ∫ x, f x ∂ν := by
    have : ∫ x, h x ∂ν - t * ν.real univ = ∫ x, (h x - t) ∂ν := by
      rw [integral_sub hhν (integrable_const t), integral_const, smul_eq_mul, mul_comm]
    rw [this]
    exact integral_mono (hhν.sub (integrable_const t)) hfν fun x => le_max_left _ _
  have e2 : ∫ x, f x ∂ν ≤ ∫ x, f x ∂G :=
    integral_mono_measure hν (ae_of_all _ fun x => le_max_right _ _) hfG
  have e3 : ∫ x, f x ∂G = ∫ θ in Ici t, (θ - t) ∂G := by
    rw [← integral_indicator measurableSet_Ici]
    apply integral_congr_ae
    filter_upwards [ae_Θ hG] with x hx
    simp only [f, h, indicator_of_mem hx]
    by_cases hxt : t ≤ x
    · rw [indicator_of_mem (show x ∈ Ici t from hxt)]; exact max_eq_left (by linarith)
    · rw [indicator_of_notMem (show x ∉ Ici t from hxt)]; exact max_eq_right (by linarith)
  rw [int_sub_eq hG, ht] at e3
  have := V_spec hG hr ht
  linarith

lemma bath_V {S : Set ℝ} (hS : MeasurableSet S) : ∫ θ in S, θ ∂G ≤ Vf G (G.real S) := by
  have hr : G.real S ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  rw [← V_spec hG hr (tq_spec hG hr)]
  exact T4.bath hS hG (tq_spec hG hr)

lemma V_ratio {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p') (hp' : p' ≤ 1) :
    Vf G p' * p ≤ Vf G p * p' := by
  have hr : p ∈ Icc (0:ℝ) 1 := ⟨hp.le, hpp.trans hp'⟩
  have hr' : p' ∈ Icc (0:ℝ) 1 := ⟨hp.le.trans hpp, hp'⟩
  rcases eq_or_lt_of_le hpp with h | h
  · rw [h]
  set t := tq G p
  set t' := tq G p'
  have h1 := tq_spec hG hr
  have h2 := tq_spec hG hr'
  have htt : t' ≤ t := by
    by_contra hc; push Not at hc
    have := T_anti (G := G) hc.le
    simp only at this; rw [h1, h2] at this; linarith
  have e := Ico_eq hG htt
  have hI : ∫ θ in Ico t' t, θ ∂G ≤ t * (p' - p) := by
    have := int_le_c hG (measurableSet_Ico (a := t') (b := t)) (c := t) (fun x hx => hx.2.le)
    rwa [Ico_mass htt, h1, h2] at this
  have hV : t * p ≤ Vf G p := by
    have := int_ge_c hG measurableSet_Ici (c := t) (S := Ici t) (fun x hx => hx)
    rwa [h1] at this
  have : Vf G p' = Vf G p + ∫ θ in Ico t' t, θ ∂G := by
    unfold Vf; rw [e]; ring
  rw [this]
  nlinarith

lemma V_ge {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) : q * priorMean G ≤ Vf G q := by
  rcases eq_or_lt_of_le hq.1 with h | h
  · rw [← h, V_zero hG]; simp
  · have := V_ratio hG h hq.2 le_rfl
    rw [V_one hG] at this; linarith

lemma ae_thr (t : ℝ) : (thresholdSet t : Set ℝ) =ᵐ[G] Ici t := by
  unfold thresholdSet; rw [inter_comm]; exact ae_inter hG _

lemma ae_iv (a b : ℝ) : (intervalSet a b : Set ℝ) =ᵐ[G] Ico a b := by
  unfold intervalSet; rw [inter_comm]
  exact (ae_inter hG _).trans Ico_ae_eq_Icc.symm

lemma thr_impl {P : ℝ} (hP : P ∈ Icc (0:ℝ) 1) :
    ∃ t, G.real (thresholdSet t) = P ∧ ∫ θ in thresholdSet t, θ ∂G = Vf G P := by
  refine ⟨tq G P, ?_, ?_⟩
  · rw [measureReal_def, measure_congr (ae_thr hG _), ← measureReal_def, tq_spec hG hP]
  · rw [setIntegral_congr_set (ae_thr hG _)]; rfl

lemma iv_impl {P J : ℝ} (hP0 : 0 < P) (hP1 : P ≤ 1) (hJ1 : J ≤ Vf G P)
    (hJ0 : priorMean G - Vf G (1 - P) ≤ J) :
    ∃ a b, a < b ∧ G.real (intervalSet a b) = P ∧ ∫ θ in intervalSet a b, θ ∂G = J := by
  set W : ℝ → ℝ := fun s => Vf G (s + P) - Vf G s
  have hW : ContinuousOn W (Icc 0 (1 - P)) := by
    apply ContinuousOn.sub
    · exact (V_cont hG).comp (continuousOn_id.add continuousOn_const)
        fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · exact (V_cont hG).mono fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hmem : J ∈ Icc (W (1 - P)) (W 0) := by
    simp only [W, sub_add_cancel, V_one hG, zero_add, V_zero hG, sub_zero]
    exact ⟨hJ0, hJ1⟩
  obtain ⟨s, hs, hsJ⟩ := intermediate_value_Icc' (by linarith) hW hmem
  have hr1 : s + P ∈ Icc (0:ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hr0 : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have m1 := tq_spec hG hr1
  have m0 := tq_spec hG hr0
  have hab : tq G (s + P) < tq G s := by
    by_contra hc; push Not at hc
    have := T_anti (G := G) hc
    simp only at this; rw [m1, m0] at this; linarith
  refine ⟨tq G (s + P), tq G s, hab, ?_, ?_⟩
  · rw [measureReal_def, measure_congr (ae_iv hG _ _), ← measureReal_def, Ico_mass hab.le, m1, m0]
    ring
  · rw [setIntegral_congr_set (ae_iv hG _ _), Ico_eq hG hab.le]
    exact hsJ

end V

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open PostLib L2

variable (E : Env) (hE : E.Standing) (h5 : E.IsSec5)

section item
variable {Θ₁ : Set ℝ} (hm : MeasurableSet Θ₁) (hs : Θ₁ ⊆ stateSpace)

include hE in
lemma det_int (f : Posterior → ℝ) : ∫ ψ, f ψ ∂(detTest E.G Θ₁) =
    E.G.real Θ₁ * f (condPost E.G Θ₁) +
      E.G.real (stateSpace \ Θ₁) * f (condPost E.G (stateSpace \ Θ₁)) := by
  have := hE.G_prob
  unfold detTest; rw [two_int (measure_ne_top _ _) (measure_ne_top _ _)]; rfl

include hE hm in
lemma cp_ne (h1 : E.G Θ₁ ≠ 0) (h0 : E.G (stateSpace \ Θ₁) ≠ 0) :
    condPost E.G (stateSpace \ Θ₁) ≠ condPost E.G Θ₁ := by
  have := hE.G_prob
  intro he
  have e1 : (condPost E.G Θ₁ : Measure ℝ) Θ₁ = 1 := by
    rw [T2.cp_coe E.G h1, Measure.smul_apply, Measure.restrict_apply hm, inter_self,
      smul_eq_mul, ENNReal.inv_mul_cancel h1 (measure_ne_top _ _)]
  have e0 : (condPost E.G (stateSpace \ Θ₁) : Measure ℝ) Θ₁ = 0 := by
    rw [T2.cp_coe E.G h0, Measure.smul_apply, Measure.restrict_apply hm]
    simp
  rw [he] at e0; rw [e0] at e1; exact zero_ne_one e1

include hE h5 in
lemma mean_cp {S : Set ℝ} (hS : MeasurableSet S) (hsS : S ⊆ stateSpace) (h1 : E.G S ≠ 0) :
    meanPayoff E.u (condPost E.G S) = (E.G.real S)⁻¹ * ∫ θ in S, θ ∂E.G := by
  have := hE.G_prob
  unfold meanPayoff; rw [T2.cp_int E.G h1]
  congr 1; exact setIntegral_congr_fun hS fun θ hθ => h5.1 θ (hsS hθ)

include hE h5 in
lemma gain_cp {S : Set ℝ} (hS : MeasurableSet S) (hsS : S ⊆ stateSpace) (h1 : E.G S ≠ 0)
    {l : ℝ} (hl : l ∈ E.Λ) :
    agentGain E.v l (condPost E.G S) = (E.G.real S)⁻¹ * (l * E.G.real S - ∫ θ in S, θ ∂E.G) := by
  have := hE.G_prob
  unfold agentGain; rw [T2.cp_int E.G h1]
  congr 1
  rw [setIntegral_congr_fun hS fun θ hθ => h5.2.1 θ (hsS hθ) l hl,
    integral_sub (integrable_const l).integrableOn (intg_id hE.G_supp).integrableOn,
    setIntegral_const, smul_eq_mul, mul_comm]

include hE hm hs in
lemma int_compl : ∫ θ in stateSpace \ Θ₁, θ ∂E.G = priorMean E.G - ∫ θ in Θ₁, θ ∂E.G := by
  have := hE.G_prob
  rw [setIntegral_sdiff hm (intg_id hE.G_supp).integrableOn hs, priorMean,
    Measure.restrict_eq_self_of_ae_mem (ae_Θ hE.G_supp)]

lemma kta_nonneg (l : ℝ) (ψ : Posterior) : 0 ≤ knownTypeAccept E l ψ := by
  unfold knownTypeAccept; split_ifs <;> norm_num

include hE h5 hm hs in
/-- the principal's payoff from a deterministic binary test with proposals after the proposal
signal. -/
lemma item_pp (hP : 0 < E.G.real Θ₁) {l : ℝ} (hl : l ∈ E.Λ) :
    valueWith (meanPayoff E.u) (knownTypeAccept E l) (detTest E.G Θ₁) {condPost E.G Θ₁} =
      if ∫ θ in Θ₁, θ ∂E.G ≤ l * E.G.real Θ₁ then ∫ θ in Θ₁, θ ∂E.G else 0 := by
  have := hE.G_prob
  have h1 : E.G Θ₁ ≠ 0 := fun h => by simp [measureReal_def, h] at hP
  unfold valueWith
  rw [det_int E hE]
  have h0 : E.G.real (stateSpace \ Θ₁) *
      onPath (meanPayoff E.u) (knownTypeAccept E l) {condPost E.G Θ₁}
        (condPost E.G (stateSpace \ Θ₁)) = 0 := by
    by_cases hz : E.G (stateSpace \ Θ₁) = 0
    · rw [measureReal_def, hz]; simp
    · simp [onPath, cp_ne E hE hm h1 hz]
  rw [h0, add_zero]
  simp only [onPath, indicator_of_mem (mem_singleton _), knownTypeAccept,
    mean_cp E hE h5 hm hs h1, gain_cp E hE h5 hm hs h1 hl]
  set P := E.G.real Θ₁
  set J := ∫ θ in Θ₁, θ ∂E.G
  have hiff : (0 ≤ P⁻¹ * (l * P - J)) ↔ J ≤ l * P := by
    constructor
    · intro h
      have := nonneg_of_mul_nonneg_right (show 0 ≤ P⁻¹ * (l * P - J) from h) (inv_pos.mpr hP)
      linarith
    · intro h; exact mul_nonneg (inv_nonneg.mpr hP.le) (by linarith)
  by_cases hc : J ≤ l * P
  · rw [if_pos (hiff.mpr hc), if_pos hc]; field_simp
  · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc]; ring

include hE h5 hm hs in
/-- the agent's payoff from a deterministic binary test. -/
lemma item_ap (hP : 0 < E.G.real Θ₁) {l : ℝ} (hl : l ∈ E.Λ) :
    ∫ ψ, ({condPost E.G Θ₁} : Set Posterior).indicator
      (fun ψ => max (agentGain E.v l ψ) 0) ψ ∂(detTest E.G Θ₁) =
      max (l * E.G.real Θ₁ - ∫ θ in Θ₁, θ ∂E.G) 0 := by
  have := hE.G_prob
  have h1 : E.G Θ₁ ≠ 0 := fun h => by simp [measureReal_def, h] at hP
  rw [det_int E hE]
  have h0 : E.G.real (stateSpace \ Θ₁) * ({condPost E.G Θ₁} : Set Posterior).indicator
      (fun ψ => max (agentGain E.v l ψ) 0) (condPost E.G (stateSpace \ Θ₁)) = 0 := by
    by_cases hz : E.G (stateSpace \ Θ₁) = 0
    · rw [measureReal_def, hz]; simp
    · simp [cp_ne E hE hm h1 hz]
  rw [h0, add_zero, indicator_of_mem (mem_singleton _), gain_cp E hE h5 hm hs h1 hl]
  set P := E.G.real Θ₁
  set J := ∫ θ in Θ₁, θ ∂E.G
  rw [mul_max_of_nonneg _ _ hP.le, mul_zero, ← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul]

include hE h5 hm hs in
/-- a deterministic binary test with proposal integral `J ≥ max(E θ, 0)` is trustworthy for a
principal who knows the type. -/
lemma item_trust (hJ0 : 0 ≤ ∫ θ in Θ₁, θ ∂E.G) (hJm : priorMean E.G ≤ ∫ θ in Θ₁, θ ∂E.G)
    (l : ℝ) :
    IsTrustworthyWith (meanPayoff E.u) (knownTypeAccept E l) (detTest E.G Θ₁)
      {condPost E.G Θ₁} := by
  have := hE.G_prob
  set ψ1 := condPost E.G Θ₁
  set ψ0 := condPost E.G (stateSpace \ Θ₁)
  have hm1 : 0 ≤ meanPayoff E.u ψ1 := by
    by_cases h1 : E.G Θ₁ = 0
    · have : ψ1 = ⟨Measure.dirac 0, inferInstance⟩ := by
        simp [ψ1, condPost, h1]; rfl
      rw [this]; unfold meanPayoff
      simp only [ProbabilityMeasure.coe_mk, integral_dirac]
      rw [h5.1 0 ⟨by norm_num, by norm_num⟩]
    · rw [mean_cp E hE h5 hm hs h1]
      exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) hJ0
  have hq := kta_nonneg E l
  intro ψ hψ ψt _
  have hsupp := two_supp (E.G Θ₁) (E.G (stateSpace \ Θ₁)) ψ1 ψ0 hψ
  have hind : ({ψ1} : Set Posterior).indicator (knownTypeAccept E l) ψt =
      knownTypeAccept E l ψ1 ∨ ({ψ1} : Set Posterior).indicator (knownTypeAccept E l) ψt = 0 := by
    by_cases ht : ψt = ψ1
    · left; rw [ht, indicator_of_mem (mem_singleton _)]
    · right; rw [indicator_of_notMem (show ψt ∉ ({ψ1} : Set Posterior) from ht)]
  by_cases hψ1 : ψ = ψ1
  · rw [hψ1]
    simp only [deviation, onPath, indicator_of_mem (mem_singleton ψ1)]
    rcases hind with e | e <;> rw [e]
    · exact max_le (mul_nonneg hm1 (hq _)) le_rfl
    · simp [mul_nonneg hm1 (hq _)]
  · have hψ0 : ψ = ψ0 := by
      rcases hsupp with h | h
      · exact absurd h hψ1
      · exact h
    have h0 : E.G (stateSpace \ Θ₁) ≠ 0 := by
      intro hz
      have e : detTest E.G Θ₁ = E.G Θ₁ • Measure.dirac ψ1 + (0:ℝ≥0∞) • Measure.dirac ψ1 := by
        unfold detTest; rw [hz, zero_smul, zero_smul]
      rw [e] at hψ
      have := two_supp (E.G Θ₁) 0 ψ1 ψ1 hψ
      rw [insert_eq_of_mem (mem_singleton _)] at this
      exact hψ1 this
    have hmeas0 : MeasurableSet (stateSpace \ Θ₁) := measurableSet_Icc.diff hm
    have hm0 : meanPayoff E.u ψ0 ≤ 0 := by
      rw [mean_cp E hE h5 hmeas0 diff_subset h0, int_compl E hE hm hs]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg) (by linarith)
    rw [hψ0]
    simp only [deviation, onPath, indicator_of_notMem (show ψ0 ∉ ({ψ1} : Set Posterior) from
      hψ0 ▸ hψ1)]
    rcases hind with e | e <;> rw [e]
    · exact max_le le_rfl (mul_nonpos_of_nonpos_of_nonneg hm0 (hq _))
    · simp

end item

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open PostLib L2

/-- proposals only after the proposal signal (none if the proposal signal has probability 0). -/
noncomputable def pset (G : Measure ℝ) (S : Set ℝ) : Set Posterior :=
  open Classical in if 0 < G.real S then {condPost G S} else ∅

lemma pset_meas (G : Measure ℝ) (S : Set ℝ) : MeasurableSet (pset G S) := by
  unfold pset; split_ifs
  · exact measurableSet_singleton _
  · exact MeasurableSet.empty

lemma pset_sub (G : Measure ℝ) (S : Set ℝ) : pset G S ⊆ {condPost G S} := by
  unfold pset; split_ifs
  · exact subset_rfl
  · exact empty_subset _

variable (E : Env) (hE : E.Standing) (h5 : E.IsSec5)

section it
variable {S : Set ℝ} (hm : MeasurableSet S) (hs : S ⊆ stateSpace)

include hE in
lemma null_int (hP : ¬ 0 < E.G.real S) : E.G S = 0 ∧ ∫ θ in S, θ ∂E.G = 0 ∧ E.G.real S = 0 := by
  have := hE.G_prob
  have h0 : E.G.real S = 0 := le_antisymm (not_lt.mp hP) measureReal_nonneg
  have hS : E.G S = 0 := (measureReal_eq_zero_iff).mp h0
  exact ⟨hS, setIntegral_measure_zero _ hS, h0⟩

include hE h5 hm hs in
lemma it_pp {l : ℝ} (hl : l ∈ E.Λ) :
    valueWith (meanPayoff E.u) (knownTypeAccept E l) (detTest E.G S) (pset E.G S) =
      if ∫ θ in S, θ ∂E.G ≤ l * E.G.real S then ∫ θ in S, θ ∂E.G else 0 := by
  by_cases hP : 0 < E.G.real S
  · simp only [pset, hP, if_true]; exact item_pp E hE h5 hm hs hP hl
  · obtain ⟨_, h1, h2⟩ := null_int E hE hP
    simp [pset, hP, valueWith, onPath, h1, h2]

include hE h5 hm hs in
lemma it_ap {l : ℝ} (hl : l ∈ E.Λ) :
    ∫ ψ, (pset E.G S).indicator (fun ψ => max (agentGain E.v l ψ) 0) ψ ∂(detTest E.G S) =
      max (l * E.G.real S - ∫ θ in S, θ ∂E.G) 0 := by
  by_cases hP : 0 < E.G.real S
  · simp only [pset, hP, if_true]; exact item_ap E hE h5 hm hs hP hl
  · obtain ⟨_, h1, h2⟩ := null_int E hE hP
    simp [pset, hP, h1, h2]

include hE h5 hm hs in
lemma it_trust (hJ0 : 0 ≤ ∫ θ in S, θ ∂E.G) (hJm : priorMean E.G ≤ ∫ θ in S, θ ∂E.G) (l : ℝ) :
    IsTrustworthyWith (meanPayoff E.u) (knownTypeAccept E l) (detTest E.G S) (pset E.G S) := by
  by_cases hP : 0 < E.G.real S
  · simp only [pset, hP, if_true]; exact item_trust E hE h5 hm hs hJ0 hJm l
  · simp only [pset, hP, if_false]; intro ψ _ ψt _; simp [deviation, onPath]

end it

/-- the mechanism of a three-layer menu: types below `c₀` get the threshold test without
proposals, types in `[c₀, c₁)` the item `S₀`, types in `[c₁, c₂)` the item `S₁`, and types
`≥ c₂` the top item `S₂`. -/
noncomputable def lmech (G : Measure ℝ) (c0 c1 c2 : ℝ) (S0 S1 S2 : Set ℝ) : Mechanism where
  τ := fun l => if l < c0 then detTest G S2 else if l < c1 then detTest G S0
    else if l < c2 then detTest G S1 else detTest G S2
  P := fun l => if l < c0 then ∅ else if l < c1 then pset G S0
    else if l < c2 then pset G S1 else pset G S2

/-- the revenue of a three-layer menu from type `l`. -/
noncomputable def lrev (c0 c1 c2 w0 w1 w2 l : ℝ) : ℝ :=
  (if c0 ≤ l then c0 * w0 else 0) + (if c1 ≤ l then c1 * w1 else 0) +
    (if c2 ≤ l then c2 * w2 else 0)

lemma lrev_meas (c0 c1 c2 w0 w1 w2 : ℝ) : Measurable (lrev c0 c1 c2 w0 w1 w2) := by
  unfold lrev
  refine (Measurable.add (Measurable.add ?_ ?_) ?_) <;>
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const

/-- feasibility data of a three-layer menu together with its implementation. -/
structure LImpl (G : Measure ℝ) (c0 c1 c2 w0 w1 w2 : ℝ) (S0 S1 S2 : Set ℝ) : Prop where
  c0_nn : 0 ≤ c0
  c01 : c0 ≤ c1
  c12 : c1 ≤ c2
  w0_nn : 0 ≤ w0
  w1_nn : 0 ≤ w1
  w2_nn : 0 ≤ w2
  ip0 : 0 ≤ c0 * w0
  ipm : priorMean G ≤ c0 * w0
  m0 : MeasurableSet S0
  m1 : MeasurableSet S1
  m2 : MeasurableSet S2
  s0 : S0 ⊆ stateSpace
  s1 : S1 ⊆ stateSpace
  s2 : S2 ⊆ stateSpace
  P0 : G.real S0 = w0
  P1 : G.real S1 = w0 + w1
  P2 : G.real S2 = w0 + w1 + w2
  J0 : ∫ θ in S0, θ ∂G = c0 * w0
  J1 : ∫ θ in S1, θ ∂G = c0 * w0 + c1 * w1
  J2 : ∫ θ in S2, θ ∂G = c0 * w0 + c1 * w1 + c2 * w2

section lm
variable {c0 c1 c2 w0 w1 w2 : ℝ} {S0 S1 S2 : Set ℝ} (h : LImpl E.G c0 c1 c2 w0 w1 w2 S0 S1 S2)
include h

lemma lm_pp {l : ℝ} (hE : E.Standing) (h5 : E.IsSec5) (hl : l ∈ E.Λ) :
    (lmech E.G c0 c1 c2 S0 S1 S2).principalPayoff E l = lrev c0 c1 c2 w0 w1 w2 l := by
  have a0 := h.w0_nn; have a1 := h.w1_nn; have a2 := h.w2_nn
  have b0 := h.c0_nn; have b1 := h.c01; have b2 := h.c12
  unfold Mechanism.principalPayoff lmech lrev
  simp only
  by_cases l0 : l < c0
  · simp only [l0, if_true, not_le.mpr l0, if_false,
      not_le.mpr (lt_of_lt_of_le l0 b1), not_le.mpr (lt_of_lt_of_le (lt_of_lt_of_le l0 b1) b2)]
    simp [valueWith, onPath]
  by_cases l1 : l < c1
  · simp only [l0, l1, if_true, if_false, not_lt.mp l0, not_le.mpr l1,
      not_le.mpr (lt_of_lt_of_le l1 b2)]
    rw [it_pp E hE h5 h.m0 h.s0 hl, h.P0, h.J0, if_pos (by nlinarith [not_lt.mp l0])]; ring
  by_cases l2 : l < c2
  · simp only [l0, l1, l2, if_true, if_false, not_lt.mp l0, not_lt.mp l1, not_le.mpr l2]
    rw [it_pp E hE h5 h.m1 h.s1 hl, h.P1, h.J1, if_pos (by nlinarith [not_lt.mp l0, not_lt.mp l1])]
    ring
  · simp only [l0, l1, l2, if_false, not_lt.mp l0, not_lt.mp l1, not_lt.mp l2, if_true]
    rw [it_pp E hE h5 h.m2 h.s2 hl, h.P2, h.J2,
      if_pos (by nlinarith [not_lt.mp l0, not_lt.mp l1, not_lt.mp l2])]

/-- the agent's payoff from the item assigned to the report `l'`, as `max (l P - J) 0`. -/
lemma lm_ap {l l' : ℝ} (hE : E.Standing) (h5 : E.IsSec5) (hl : l ∈ E.Λ) :
    (lmech E.G c0 c1 c2 S0 S1 S2).agentPayoff E l l' =
      if l' < c0 then 0 else if l' < c1 then max ((l - c0) * w0) 0
      else if l' < c2 then max ((l - c0) * w0 + (l - c1) * w1) 0
      else max ((l - c0) * w0 + (l - c1) * w1 + (l - c2) * w2) 0 := by
  unfold Mechanism.agentPayoff lmech
  simp only
  by_cases l0 : l' < c0
  · simp [l0]
  by_cases l1 : l' < c1
  · simp only [l0, l1, if_true, if_false]
    rw [it_ap E hE h5 h.m0 h.s0 hl, h.P0, h.J0]; ring_nf
  by_cases l2 : l' < c2
  · simp only [l0, l1, l2, if_true, if_false]
    rw [it_ap E hE h5 h.m1 h.s1 hl, h.P1, h.J1]; ring_nf
  · simp only [l0, l1, l2, if_false]
    rw [it_ap E hE h5 h.m2 h.s2 hl, h.P2, h.J2]; ring_nf

theorem lm_adm (hE : E.Standing) (h5 : E.IsSec5) :
    (lmech E.G c0 c1 c2 S0 S1 S2).IsAdmissible E := by
  have a0 := h.w0_nn; have a1 := h.w1_nn; have a2 := h.w2_nn
  have b0 := h.c0_nn; have b1 := h.c01; have b2 := h.c12
  have ip0 := h.ip0; have ipm := h.ipm
  have hJ1a : 0 ≤ ∫ θ in S1, θ ∂E.G := by rw [h.J1]; nlinarith
  have hJ1b : priorMean E.G ≤ ∫ θ in S1, θ ∂E.G := by rw [h.J1]; nlinarith
  have hJ2a : 0 ≤ ∫ θ in S2, θ ∂E.G := by rw [h.J2]; nlinarith
  have hJ2b : priorMean E.G ≤ ∫ θ in S2, θ ∂E.G := by rw [h.J2]; nlinarith
  refine ⟨fun l _ => ?_, fun l hl l' _ => ?_, ?_⟩
  · unfold lmech; simp only
    split_ifs
    · exact ⟨T2.detTest_test E hE h.m2 h.s2, MeasurableSet.empty,
        fun ψ _ ψt _ => by simp [deviation, onPath]⟩
    · exact ⟨T2.detTest_test E hE h.m0 h.s0, pset_meas _ _,
        it_trust E hE h5 h.m0 h.s0 (by rw [h.J0]; exact ip0) (by rw [h.J0]; exact ipm) l⟩
    · exact ⟨T2.detTest_test E hE h.m1 h.s1, pset_meas _ _,
        it_trust E hE h5 h.m1 h.s1 hJ1a hJ1b l⟩
    · exact ⟨T2.detTest_test E hE h.m2 h.s2, pset_meas _ _,
        it_trust E hE h5 h.m2 h.s2 hJ2a hJ2b l⟩
  · rw [lm_ap E h hE h5 hl, lm_ap E h hE h5 hl]
    have m1 : ∀ x : ℝ, x ≤ max x 0 := fun x => le_max_left _ _
    have m2 : ∀ x : ℝ, 0 ≤ max x 0 := fun x => le_max_right _ _
    have e : ∀ x : ℝ, 0 ≤ x → max x 0 = x := fun x hx => max_eq_left hx
    have e' : ∀ x : ℝ, x ≤ 0 → max x 0 = 0 := fun x hx => max_eq_right hx
    have key : ∀ x y : ℝ, x ≤ y → max x 0 ≤ max y 0 := fun x y hxy => max_le_max hxy le_rfl
    by_cases l0 : l < c0
    · have q0 : (l - c0) * w0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) a0
      have q1 : (l - c1) * w1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) a1
      have q2 : (l - c2) * w2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) a2
      simp only [l0, if_true]
      split_ifs <;> first | exact le_rfl | (rw [e' _ (by linarith)])
    by_cases l1 : l < c1
    · have q0 : 0 ≤ (l - c0) * w0 := mul_nonneg (by linarith) a0
      have q1 : (l - c1) * w1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) a1
      have q2 : (l - c2) * w2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) a2
      simp only [l0, l1, if_true, if_false]
      split_ifs <;> first | exact m2 _ | exact key _ _ (by linarith)
    by_cases l2 : l < c2
    · have q0 : 0 ≤ (l - c0) * w0 := mul_nonneg (by linarith) a0
      have q1 : 0 ≤ (l - c1) * w1 := mul_nonneg (by linarith) a1
      have q2 : (l - c2) * w2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) a2
      simp only [l0, l1, l2, if_true, if_false]
      split_ifs <;> first | exact m2 _ | exact key _ _ (by linarith)
    · have q0 : 0 ≤ (l - c0) * w0 := mul_nonneg (by linarith) a0
      have q1 : 0 ≤ (l - c1) * w1 := mul_nonneg (by linarith) a1
      have q2 : 0 ≤ (l - c2) * w2 := mul_nonneg (by linarith) a2
      simp only [l0, l1, l2, if_false]
      split_ifs <;> first | exact m2 _ | exact key _ _ (by linarith)
  · have hΛ : ∀ᵐ l ∂E.F, l ∈ E.Λ := by rw [ae_iff]; exact hE.F_supp
    refine (lrev_meas c0 c1 c2 w0 w1 w2).aestronglyMeasurable.congr ?_
    filter_upwards [hΛ] with l hl
    exact (lm_pp E h hE h5 hl).symm

theorem lm_value (hE : E.Standing) (h5 : E.IsSec5) :
    (lmech E.G c0 c1 c2 S0 S1 S2).value E =
      c0 * w0 * E.F.real (Ici c0) + c1 * w1 * E.F.real (Ici c1) + c2 * w2 * E.F.real (Ici c2) := by
  have := hE.F_prob
  have hΛ : ∀ᵐ l ∂E.F, l ∈ E.Λ := by rw [ae_iff]; exact hE.F_supp
  unfold Mechanism.value
  rw [integral_congr_ae (g := lrev c0 c1 c2 w0 w1 w2) (by
    filter_upwards [hΛ] with l hl using lm_pp E h hE h5 hl)]
  have ei : ∀ c a : ℝ, ∫ l, (if c ≤ l then a else 0) ∂E.F = a * E.F.real (Ici c) := by
    intro c a
    have : (fun l => if c ≤ l then a else 0) = (Ici c).indicator (fun _ => a) := by
      funext l; simp [indicator, mem_Ici]
    rw [this, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]
  have ii : ∀ c a : ℝ, Integrable (fun l => if c ≤ l then a else 0) E.F := fun c a =>
    Integrable.of_bound (Measurable.ite measurableSet_Ici measurable_const
      measurable_const).aestronglyMeasurable |a|
      (ae_of_all _ fun l => by split_ifs <;> simp)
  unfold lrev
  have i01 : Integrable (fun l => (if c0 ≤ l then c0 * w0 else 0) +
      (if c1 ≤ l then c1 * w1 else 0)) E.F := (ii _ _).add (ii _ _)
  rw [integral_add i01 (ii _ _), integral_add (ii _ _) (ii _ _), ei, ei, ei]

end lm

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open PostLib L2

section impl
variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] (hG : G stateSpaceᶜ = 0)
include hG

lemma iv_sub (a b : ℝ) : intervalSet a b ⊆ stateSpace := inter_subset_left
lemma iv_meas (a b : ℝ) : MeasurableSet (intervalSet a b) := measurableSet_Icc.inter measurableSet_Icc

/-- an item `(P, J)` with `P m₀ ≤ J ≤ V(P)`, `J ≥ 0`, is implemented by an interval. -/
lemma item_iv {P J : ℝ} (hP0 : 0 ≤ P) (hP1 : P ≤ 1) (hJ1 : J ≤ Vf G P)
    (hJ0 : P * priorMean G ≤ J) (hJ00 : 0 ≤ J) :
    ∃ a b, a < b ∧ G.real (intervalSet a b) = P ∧ ∫ θ in intervalSet a b, θ ∂G = J := by
  rcases eq_or_lt_of_le hP0 with h | h
  · have hJ : J = 0 := le_antisymm (by rw [← h, V_zero hG] at hJ1; exact hJ1) hJ00
    have he : intervalSet 2 3 = ∅ := by
      ext x; simp only [intervalSet, stateSpace, mem_inter_iff, mem_Icc, mem_empty_iff_false,
        iff_false, not_and, and_imp]
      intro _ h1 h2; linarith
    refine ⟨2, 3, by norm_num, ?_, ?_⟩ <;> rw [he] <;> simp [← h, hJ]
  · refine iv_impl hG h hP1 hJ1 ?_
    have := V_ge hG (q := 1 - P) ⟨by linarith, by linarith⟩
    nlinarith

/-- the implementation of a feasible three-layer menu whose top item binds the feasibility
constraint: two interval tests and a threshold test. -/
theorem impl {c0 c1 c2 w0 w1 w2 : ℝ} (b0 : 0 ≤ c0) (b1 : c0 ≤ c1) (b2 : c1 ≤ c2)
    (a0 : 0 ≤ w0) (a1 : 0 ≤ w1) (a2 : 0 ≤ w2) (hs : w0 + w1 + w2 ≤ 1)
    (ip0 : 0 ≤ c0 * w0) (ipm : priorMean G ≤ c0 * w0)
    (hbind : c0 * w0 + c1 * w1 + c2 * w2 = Vf G (w0 + w1 + w2)) :
    ∃ t a0 b0 a1 b1, a0 < b0 ∧ a1 < b1 ∧
      LImpl G c0 c1 c2 w0 w1 w2 (intervalSet a0 b0) (intervalSet a1 b1) (thresholdSet t) := by
  set P2 := w0 + w1 + w2
  obtain ⟨t, ht1, ht2⟩ := thr_impl hG (P := P2) ⟨by positivity, hs⟩
  have hm : ∀ P, 0 ≤ P → P ≤ 1 → P * priorMean G ≤ max (priorMean G) 0 := by
    intro P h0 h1
    rcases le_total 0 (priorMean G) with hm | hm
    · rw [max_eq_left hm]; nlinarith
    · rw [max_eq_right hm]; nlinarith
  have hmax : max (priorMean G) 0 ≤ c0 * w0 := max_le ipm ip0
  -- feasibility of the lower items
  have f1 : c0 * w0 + c1 * w1 ≤ Vf G (w0 + w1) := by
    rcases eq_or_lt_of_le (show 0 ≤ w0 + w1 by positivity) with h | h
    · have e0 : w0 = 0 := by linarith
      have e1 : w1 = 0 := by linarith
      rw [← h, V_zero hG, e0, e1]; simp
    · have hr := V_ratio hG h (show w0 + w1 ≤ P2 by simp only [P2]; linarith) hs
      have hP2 : 0 < P2 := by simp only [P2]; linarith
      have k1 : (c0 * w0 + c1 * w1) * P2 ≤ (c0 * w0 + c1 * w1 + c2 * w2) * (w0 + w1) := by
        simp only [P2]; nlinarith [mul_nonneg a0 a2, mul_nonneg a1 a2, mul_nonneg (sub_nonneg.mpr b1) (mul_nonneg a0 a2),
          mul_nonneg (sub_nonneg.mpr b2) (mul_nonneg a1 a2), mul_nonneg (sub_nonneg.mpr b2) (mul_nonneg a0 a2)]
      rw [hbind] at k1
      by_contra hc; push Not at hc
      nlinarith
  have f0 : c0 * w0 ≤ Vf G w0 := by
    rcases eq_or_lt_of_le a0 with h | h
    · rw [← h, V_zero hG]; simp
    · have hr := V_ratio hG h (show w0 ≤ P2 by simp only [P2]; linarith) hs
      have hP2 : 0 < P2 := by simp only [P2]; linarith
      have k1 : (c0 * w0) * P2 ≤ (c0 * w0 + c1 * w1 + c2 * w2) * w0 := by
        simp only [P2]; nlinarith [mul_nonneg (sub_nonneg.mpr b1) (mul_nonneg a0 a1),
          mul_nonneg (sub_nonneg.mpr (b1.trans b2)) (mul_nonneg a0 a2)]
      rw [hbind] at k1
      by_contra hc; push Not at hc
      nlinarith
  obtain ⟨x0, y0, hxy0, m0', j0'⟩ := item_iv hG a0 (by linarith) f0
    ((hm w0 a0 (by linarith)).trans hmax) ip0
  obtain ⟨x1, y1, hxy1, m1', j1'⟩ := item_iv hG (show 0 ≤ w0 + w1 by positivity) (by linarith) f1
    ((hm _ (by positivity) (by linarith)).trans (by nlinarith)) (by nlinarith)
  refine ⟨t, x0, y0, x1, y1, hxy0, hxy1, ⟨b0, b1, b2, a0, a1, a2, ip0, ipm, iv_meas hG _ _,
    iv_meas hG _ _, thr_meas t, iv_sub hG _ _, iv_sub hG _ _, thr_sub t, m0', m1', ht1, j0', j1', ?_⟩⟩
  rw [ht2, hbind]

end impl

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open PostLib L2

/-- `V` clamped to `[0, 1]`. -/
noncomputable def Vc (G : Measure ℝ) (r : ℝ) : ℝ := Vf G (max 0 (min 1 r))

lemma Vc_eq (G : Measure ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : Vc G r = Vf G r := by
  unfold Vc; rw [min_eq_right h1, max_eq_right h0]

/-- the value of a three-layer menu `x = (c₀, c₁, c₂, w₀, w₁, w₂)`. -/
noncomputable def lval (F : Measure ℝ) (x : Fin 6 → ℝ) : ℝ :=
  x 0 * x 3 * F.real (Ici (x 0)) + x 1 * x 4 * F.real (Ici (x 1)) +
    x 2 * x 5 * F.real (Ici (x 2))

/-- feasible three-layer menus. -/
def Feas (G : Measure ℝ) : Set (Fin 6 → ℝ) :=
  {x | 0 ≤ x 0} ∩ {x | x 0 ≤ x 1} ∩ {x | x 1 ≤ x 2} ∩ {x | x 2 ≤ 1} ∩ {x | 0 ≤ x 3} ∩
    {x | 0 ≤ x 4} ∩ {x | 0 ≤ x 5} ∩ {x | x 3 + x 4 + x 5 ≤ 1} ∩
    {x | priorMean G ≤ x 0 * x 3} ∩
    {x | x 0 * x 3 + x 1 * x 4 + x 2 * x 5 ≤ Vc G (x 3 + x 4 + x 5)}

lemma mem_Feas {G : Measure ℝ} {x : Fin 6 → ℝ} : x ∈ Feas G ↔
    0 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1 ∧ 0 ≤ x 3 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5 ∧
      x 3 + x 4 + x 5 ≤ 1 ∧ priorMean G ≤ x 0 * x 3 ∧
      x 0 * x 3 + x 1 * x 4 + x 2 * x 5 ≤ Vc G (x 3 + x 4 + x 5) := by
  simp only [Feas, mem_inter_iff, mem_setOf_eq]; tauto

lemma usc_tail (F : Measure ℝ) [IsFiniteMeasure F] :
    UpperSemicontinuous (fun c => F.real (Ici c)) := by
  intro c y hy
  have hy0 : 0 < y := lt_of_le_of_lt measureReal_nonneg hy
  set s : ℕ → Set ℝ := fun n => Ici (c - 1 / ((n:ℝ) + 1))
  have hanti : Antitone s := by
    intro n m hnm
    apply Ici_subset_Ici.mpr
    have : (1:ℝ) / ((m:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    linarith
  have hint : (⋂ n, s n) = Ici c := by
    ext x; simp only [s, mem_iInter, mem_Ici]
    constructor
    · intro h
      by_contra hc; push Not at hc
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
      have := h n; linarith
    · intro h n; have : 0 < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ici.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hint] at ht
  have hlt : F (Ici c) < ENNReal.ofReal y := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top F (Ici c))]
    exact (ENNReal.ofReal_lt_ofReal_iff hy0).mpr hy
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hlt)).exists
  have hpos : 0 < 1 / ((n:ℝ) + 1) := by positivity
  filter_upwards [Ioi_mem_nhds (show c - 1 / ((n:ℝ) + 1) < c by linarith)] with c' hc'
  have hsub : Ici c' ⊆ s n := Ici_subset_Ici.mpr (le_of_lt hc')
  have : F (Ici c') < ENNReal.ofReal y := lt_of_le_of_lt (measure_mono hsub) hn
  rw [measureReal_def]
  exact (ENNReal.toReal_lt_of_lt_ofReal this)

lemma usc_mul {X : Type*} [TopologicalSpace X] {s : Set X} {A g : X → ℝ} (hA : Continuous A)
    (hA0 : ∀ x ∈ s, 0 ≤ A x) (hg : UpperSemicontinuous g) (hg0 : ∀ x, 0 ≤ g x) :
    UpperSemicontinuousOn (fun x => A x * g x) s := by
  intro x hx y hy
  set a := A x
  set b := g x
  have ha := hA0 x hx
  have hb := hg0 x
  set η := min 1 ((y - a * b) / (a + b + 2))
  have hη : 0 < η := lt_min one_pos (div_pos (by linarith) (by linarith))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η * (a + b + 2) ≤ y - a * b := by
    have := min_le_right 1 ((y - a * b) / (a + b + 2))
    rwa [le_div_iff₀ (by linarith)] at this
  have e1 : ∀ᶠ x' in 𝓝 x, A x' < a + η :=
    hA.continuousAt.eventually (Iio_mem_nhds (by linarith))
  have e2 : ∀ᶠ x' in 𝓝 x, g x' < b + η := hg x (b + η) (by linarith)
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, self_mem_nhdsWithin] with x' h1 h2 h3
  have := hA0 x' h3
  have k1 : A x' * g x' ≤ A x' * (b + η) := mul_le_mul_of_nonneg_left h2.le this
  have k2 : A x' * (b + η) ≤ (a + η) * (b + η) := mul_le_mul_of_nonneg_right h1.le (by linarith)
  nlinarith

section opt
variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] (hG : G stateSpaceᶜ = 0)
include hG

lemma Vc_cont : Continuous (Vc G) := by
  have hc : Continuous (fun r : ℝ => max 0 (min 1 r)) := by fun_prop
  exact (V_cont hG).comp_continuous hc fun r => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma Feas_closed : IsClosed (Feas G) := by
  have c : ∀ i : Fin 6, Continuous (fun x : Fin 6 → ℝ => x i) := fun i => continuous_apply i
  unfold Feas
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
    (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  all_goals first
    | exact isClosed_le continuous_const (c _)
    | exact isClosed_le (c _) (c _)
    | exact isClosed_le (c _) continuous_const
    | skip
  · exact isClosed_le ((c 3).add (c 4) |>.add (c 5)) continuous_const
  · exact isClosed_le continuous_const ((c 0).mul (c 3))
  · exact isClosed_le (((c 0).mul (c 3)).add ((c 1).mul (c 4)) |>.add ((c 2).mul (c 5)))
      ((Vc_cont hG).comp (((c 3).add (c 4)).add (c 5)))

lemma Feas_compact : IsCompact (Feas G) := by
  apply (isCompact_univ_pi (fun _ : Fin 6 => isCompact_Icc (a := (0:ℝ)) (b := 1))).of_isClosed_subset
    (Feas_closed hG)
  intro x hx
  rw [mem_Feas] at hx
  obtain ⟨h0, h01, h12, h2, h3, h4, h5, hs, _, _⟩ := hx
  have b3 : x 3 ≤ 1 := by linarith
  have b4 : x 4 ≤ 1 := by linarith
  have b5 : x 5 ≤ 1 := by linarith
  intro i _
  fin_cases i
  · exact ⟨h0, h01.trans (h12.trans h2)⟩
  · exact ⟨h0.trans h01, h12.trans h2⟩
  · exact ⟨(h0.trans h01).trans h12, h2⟩
  · exact ⟨h3, b3⟩
  · exact ⟨h4, b4⟩
  · exact ⟨h5, b5⟩

lemma Feas_ne : (Feas G).Nonempty := by
  rcases le_or_gt (priorMean G) 0 with hm | hm
  · refine ⟨fun _ => 0, ?_⟩
    rw [mem_Feas]; simp only [le_refl, mul_zero, add_zero, true_and, zero_le_one]
    refine ⟨hm, ?_⟩
    rw [Vc_eq G le_rfl zero_le_one, V_zero hG]
  · have hm1 : priorMean G ≤ 1 := by
      rw [← V_one hG]; have := V_le_abs hG (r := 1) ⟨zero_le_one, le_rfl⟩
      exact (le_abs_self _).trans this
    refine ⟨![priorMean G, priorMean G, priorMean G, 1, 0, 0], ?_⟩
    rw [mem_Feas]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, le_refl, mul_one,
      mul_zero, add_zero, zero_le_one, true_and]
    refine ⟨hm.le, hm1, ?_⟩
    rw [Vc_eq G zero_le_one le_rfl, V_one hG]

variable (F : Measure ℝ) [IsFiniteMeasure F]

lemma lval_usc : UpperSemicontinuousOn (lval F) (Feas G) := by
  have c : ∀ i : Fin 6, Continuous (fun x : Fin 6 → ℝ => x i) := fun i => continuous_apply i
  have hu : ∀ i : Fin 6, UpperSemicontinuous (fun x : Fin 6 → ℝ => F.real (Ici (x i))) := by
    intro i x y hy
    exact ((c i).tendsto x).eventually (usc_tail F (x i) y hy)
  have t : ∀ i j : Fin 6, (∀ x ∈ Feas G, 0 ≤ x i * x j) →
      UpperSemicontinuousOn (fun x : Fin 6 → ℝ => x i * x j * F.real (Ici (x i))) (Feas G) :=
    fun i j h => usc_mul ((c i).mul (c j)) h (hu i) (fun _ => measureReal_nonneg)
  have f : ∀ x ∈ Feas G, 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3 ∧ 0 ≤ x 4 ∧ 0 ≤ x 5 := by
    intro x hx; rw [mem_Feas] at hx
    obtain ⟨h0, h01, h12, _, h3, h4, h5, _⟩ := hx
    exact ⟨h0, by linarith, by linarith, h3, h4, h5⟩
  unfold lval
  refine ((t 0 3 ?_).add (t 1 4 ?_)).add (t 2 5 ?_)
  · intro x hx; have := f x hx; exact mul_nonneg this.1 this.2.2.2.1
  · intro x hx; have := f x hx; exact mul_nonneg this.2.1 this.2.2.2.2.1
  · intro x hx; have := f x hx; exact mul_nonneg this.2.2.1 this.2.2.2.2.2

theorem exists_opt : ∃ x ∈ Feas G, ∀ y ∈ Feas G, lval F y ≤ lval F x := by
  obtain ⟨x, hx, hmax⟩ := (lval_usc hG F).exists_isMaxOn (Feas_ne hG) (Feas_compact hG)
  exact ⟨x, hx, fun y hy => hmax hy⟩

end opt

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open PostLib L2

section norm
variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] (hG : G stateSpaceᶜ = 0)
variable (F : Measure ℝ) [IsFiniteMeasure F]
include hG

def Binds (G : Measure ℝ) (x : Fin 6 → ℝ) : Prop :=
  x 0 * x 3 + x 1 * x 4 + x 2 * x 5 = Vf G (x 3 + x 4 + x 5)

lemma bind_step {x : Fin 6 → ℝ} (hx : x ∈ Feas G) :
    ∃ y ∈ Feas G, y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = x 2 ∧ lval F x ≤ lval F y ∧ Binds G y := by
  rw [mem_Feas] at hx
  obtain ⟨h0, h01, h12, h2, h3, h4, h5, hs, hm, hJ⟩ := hx
  set P := x 3 + x 4 + x 5
  set J := x 0 * x 3 + x 1 * x 4 + x 2 * x 5
  set φ : ℝ → ℝ := fun d => Vc G (P + d) - J - x 2 * d
  have hφ : ContinuousOn φ (Icc 0 (1 - P)) :=
    (((Vc_cont hG).comp (continuous_const.add continuous_id)).sub continuous_const |>.sub
      (continuous_const.mul continuous_id)).continuousOn
  have hP0 : 0 ≤ P := by simp only [P]; linarith
  have hJm : priorMean G ≤ J := by
    simp only [J]; nlinarith [mul_nonneg (h0.trans h01) h4, mul_nonneg ((h0.trans h01).trans h12) h5]
  have hmem : (0:ℝ) ∈ Icc (φ (1 - P)) (φ 0) := by
    simp only [φ, add_sub_cancel, Vc_eq G zero_le_one le_rfl, V_one hG, add_zero, mul_zero,
      sub_zero, mem_Icc]
    constructor
    · nlinarith [mul_nonneg (h0.trans (h01.trans h12)) (show 0 ≤ 1 - P by linarith)]
    · linarith
  obtain ⟨d, hd, hφd⟩ := intermediate_value_Icc' (by linarith) hφ hmem
  have hF : 0 ≤ F.real (Ici (x 2)) := measureReal_nonneg
  refine ⟨![x 0, x 1, x 2, x 3, x 4, x 5 + d], ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [mem_Feas]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨h0, h01, h12, h2, h3, h4, by linarith [hd.1], by linarith [hd.2], hm, ?_⟩
    have : x 3 + x 4 + (x 5 + d) = P + d := by simp only [P]; ring
    rw [this]; simp only [φ] at hφd; nlinarith
  · unfold lval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [mul_nonneg (mul_nonneg ((h0.trans h01).trans h12) hd.1) hF]
  · unfold Binds
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have : x 3 + x 4 + (x 5 + d) = P + d := by simp only [P]; ring
    rw [this, ← Vc_eq G (by linarith [hd.1]) (by linarith [hd.2])]
    simp only [φ] at hφd; linarith

lemma merge2 {x : Fin 6 → ℝ} (hx : x ∈ Feas G) (hF : F.real (Ici (x 2)) = 0) :
    ![x 0, x 1, x 1, x 3, x 4, x 5] ∈ Feas G ∧ lval F x ≤ lval F ![x 0, x 1, x 1, x 3, x 4, x 5] := by
  rw [mem_Feas] at hx
  obtain ⟨h0, h01, h12, h2, h3, h4, h5, hs, hm, hJ⟩ := hx
  constructor
  · rw [mem_Feas]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨h0, h01, le_rfl, h12.trans h2, h3, h4, h5, hs, hm, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right h12 h5]
  · unfold lval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hF, mul_zero, add_zero]
    nlinarith [mul_nonneg (mul_nonneg (h0.trans h01) h5) (measureReal_nonneg (μ := F) (s := Ici (x 1)))]

lemma merge1 {x : Fin 6 → ℝ} (hx : x ∈ Feas G) (hF : F.real (Ici (x 1)) = 0) :
    ![x 0, x 0, x 0, x 3, x 4, x 5] ∈ Feas G ∧ lval F x ≤ lval F ![x 0, x 0, x 0, x 3, x 4, x 5] := by
  rw [mem_Feas] at hx
  obtain ⟨h0, h01, h12, h2, h3, h4, h5, hs, hm, hJ⟩ := hx
  have hF2 : F.real (Ici (x 2)) = 0 :=
    le_antisymm (hF ▸ measureReal_mono (Ici_subset_Ici.mpr h12)) measureReal_nonneg
  constructor
  · rw [mem_Feas]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨h0, le_rfl, le_rfl, (h01.trans h12).trans h2, h3, h4, h5, hs, hm, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right h01 h4, mul_le_mul_of_nonneg_right (h01.trans h12) h5]
  · unfold lval
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hF, hF2, mul_zero,
      add_zero]
    have := measureReal_nonneg (μ := F) (s := Ici (x 0))
    nlinarith [mul_nonneg (mul_nonneg h0 h4) this, mul_nonneg (mul_nonneg h0 h5) this]

/-- normalization of a feasible three-layer menu: the top item binds, and some type in `Λ` is
assigned the threshold test (it is either below `c₀` or at least `c₂`). -/
theorem normalize {Λ : Set ℝ} (hΛ : Λ.Nonempty) (hFΛ : F Λᶜ = 0) {x : Fin 6 → ℝ}
    (hx : x ∈ Feas G) :
    ∃ y ∈ Feas G, lval F x ≤ lval F y ∧ Binds G y ∧ ∃ l ∈ Λ, l < y 0 ∨ y 2 ≤ l := by
  have hnull : ∀ c, (∀ l ∈ Λ, l < c) → F.real (Ici c) = 0 := by
    intro c hc
    rw [measureReal_eq_zero_iff]
    exact measure_mono_null (show Ici c ⊆ Λᶜ from fun l hl hlΛ => absurd hl (not_le.mpr (hc l hlΛ))) hFΛ
  obtain ⟨y1, hy1, e0, e1, e2, v1, b1⟩ := bind_step hG F hx
  by_cases c1 : ∃ l ∈ Λ, l < y1 0 ∨ y1 2 ≤ l
  · exact ⟨y1, hy1, v1, b1, c1⟩
  push Not at c1
  have hF2 : F.real (Ici (y1 2)) = 0 := hnull _ fun l hl => (c1 l hl).2
  obtain ⟨hz, vz⟩ := merge2 hG F hy1 hF2
  obtain ⟨y2, hy2, f0, f1, f2, v2, b2⟩ := bind_step hG F hz
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at f0 f1 f2
  by_cases c2 : ∃ l ∈ Λ, l < y2 0 ∨ y2 2 ≤ l
  · exact ⟨y2, hy2, v1.trans (vz.trans v2), b2, c2⟩
  push Not at c2
  have hF1 : F.real (Ici (y2 1)) = 0 := hnull _ fun l hl => by
    have := (c2 l hl).2; rw [f2, ← f1] at this; exact this
  obtain ⟨hw, vw⟩ := merge1 hG F hy2 hF1
  obtain ⟨y3, hy3, g0, g1, g2, v3, b3⟩ := bind_step hG F hw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at g0 g1 g2
  obtain ⟨l, hl⟩ := hΛ
  refine ⟨y3, hy3, v1.trans (vz.trans (v2.trans (vw.trans v3))), b3, l, hl, ?_⟩
  rcases lt_or_ge l (y3 0) with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [g2, ← g0]; exact h)

end norm

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5

section lp
variable (r : ℝ → ℝ)

/-- three layers with sorted cutoffs reduce to two. -/
lemma reduce3_sorted {a b c wa wb wc : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (ha : 0 ≤ wa) (hb : 0 ≤ wb)
    (hc : 0 ≤ wc) :
    ∃ c1 w1 c2 w2, c1 ∈ ({a, b, c} : Set ℝ) ∧ c2 ∈ ({a, b, c} : Set ℝ) ∧ c1 ≤ c2 ∧ 0 ≤ w1 ∧
      0 ≤ w2 ∧ w1 + w2 = wa + wb + wc ∧ c1 * w1 + c2 * w2 = a * wa + b * wb + c * wc ∧
      wa * r a + wb * r b + wc * r c ≤ w1 * r c1 + w2 * r c2 := by
  rcases eq_or_lt_of_le (hab.trans hbc) with hac | hac
  · have e1 : b = a := le_antisymm (hac ▸ hbc) hab
    have e2 : c = a := hac.symm
    refine ⟨a, wa + wb + wc, a, 0, by simp, by simp, le_rfl, by positivity, le_rfl, by ring,
      by rw [e1, e2]; ring, by rw [e1, e2]; ring_nf; exact le_rfl⟩
  have hca : 0 < c - a := by linarith
  set α := (c - b) / (c - a) with hα
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hca.le
  have hα1 : α ≤ 1 := (div_le_one hca).mpr (by linarith)
  have hb' : b = α * a + (1 - α) * c := by
    rw [hα]; field_simp; ring
  by_cases hK : r b ≤ α * r a + (1 - α) * r c
  · refine ⟨a, wa + α * wb, c, wc + (1 - α) * wb, by simp, by simp, hac.le, by positivity,
      by nlinarith, by ring, by rw [hb']; ring, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hK hb]
  push Not at hK
  by_cases hcmp : (1 - α) * wa ≤ α * wc
  · rcases eq_or_lt_of_le hα0 with h0 | h0
    · have hwa : wa = 0 := by rw [← h0] at hcmp; linarith
      refine ⟨b, wb, c, wc, by simp, by simp, hbc, hb, hc, by rw [hwa]; ring,
        by rw [hwa]; ring, by rw [hwa]; simp⟩
    · set s := wa / α
      have hs : α * s = wa := by simp only [s]; field_simp
      have hs0 : 0 ≤ s := div_nonneg ha h0.le
      refine ⟨b, wb + s, c, wc - (1 - α) * s, by simp, by simp, hbc, by positivity, ?_, ?_, ?_, ?_⟩
      · have : (1 - α) * s * α ≤ wc * α := by nlinarith
        nlinarith
      · rw [← hs]; ring
      · rw [hb', ← hs]; ring
      · have : 0 ≤ s * (r b - (α * r a + (1 - α) * r c)) := mul_nonneg hs0 (by linarith)
        rw [← hs]
        linarith
  · push Not at hcmp
    have h1 : 0 < 1 - α := by
      by_contra hc'; push Not at hc'
      nlinarith [mul_nonneg hα0 hc]
    set s := wc / (1 - α)
    have hs : (1 - α) * s = wc := by simp only [s]; field_simp
    have hs0 : 0 ≤ s := div_nonneg hc h1.le
    refine ⟨a, wa - α * s, b, wb + s, by simp, by simp, hab, ?_, by positivity, ?_, ?_, ?_⟩
    · have : α * s * (1 - α) ≤ wa * (1 - α) := by nlinarith
      nlinarith
    · rw [← hs]; ring
    · rw [hb', ← hs]; ring
    · have : 0 ≤ s * (r b - (α * r a + (1 - α) * r c)) := mul_nonneg hs0 (by linarith)
      rw [← hs]
      linarith

lemma reduce3 {a b c wa wb wc : ℝ} (ha : 0 ≤ wa) (hb : 0 ≤ wb) (hc : 0 ≤ wc) :
    ∃ c1 w1 c2 w2, c1 ∈ ({a, b, c} : Set ℝ) ∧ c2 ∈ ({a, b, c} : Set ℝ) ∧ c1 ≤ c2 ∧ 0 ≤ w1 ∧
      0 ≤ w2 ∧ w1 + w2 = wa + wb + wc ∧ c1 * w1 + c2 * w2 = a * wa + b * wb + c * wc ∧
      wa * r a + wb * r b + wc * r c ≤ w1 * r c1 + w2 * r c2 := by
  have perm : ∀ x y z : ℝ, ({x, y, z} : Set ℝ) = {a, b, c} → ∀ c1, c1 ∈ ({x, y, z} : Set ℝ) →
      c1 ∈ ({a, b, c} : Set ℝ) := fun x y z h c1 hc1 => h ▸ hc1
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3
  all_goals first
    | (obtain ⟨c1, w1, c2, w2, m1, m2, o, p1, p2, s1, s2, v⟩ := reduce3_sorted r h1 h2 ha hb hc
       exact ⟨c1, w1, c2, w2, m1, m2, o, p1, p2, by linarith, by linarith, by linarith⟩)
    | (obtain ⟨c1, w1, c2, w2, m1, m2, o, p1, p2, s1, s2, v⟩ := reduce3_sorted r h3 h2 ha hc hb
       refine ⟨c1, w1, c2, w2, perm a c b (by ext; simp; tauto) c1 m1,
         perm a c b (by ext; simp; tauto) c2 m2, o, p1, p2, by linarith, by linarith, by linarith⟩)
    | (obtain ⟨c1, w1, c2, w2, m1, m2, o, p1, p2, s1, s2, v⟩ := reduce3_sorted r h1 h3 hb ha hc
       refine ⟨c1, w1, c2, w2, perm b a c (by ext; simp; tauto) c1 m1,
         perm b a c (by ext; simp; tauto) c2 m2, o, p1, p2, by linarith, by linarith, by linarith⟩)
    | (obtain ⟨c1, w1, c2, w2, m1, m2, o, p1, p2, s1, s2, v⟩ := reduce3_sorted r h2 h3 hb hc ha
       refine ⟨c1, w1, c2, w2, perm b c a (by ext; simp; tauto) c1 m1,
         perm b c a (by ext; simp; tauto) c2 m2, o, p1, p2, by linarith, by linarith, by linarith⟩)
    | (obtain ⟨c1, w1, c2, w2, m1, m2, o, p1, p2, s1, s2, v⟩ := reduce3_sorted r h3 h1 hc ha hb
       refine ⟨c1, w1, c2, w2, perm c a b (by ext; simp; tauto) c1 m1,
         perm c a b (by ext; simp; tauto) c2 m2, o, p1, p2, by linarith, by linarith, by linarith⟩)
    | (obtain ⟨c1, w1, c2, w2, m1, m2, o, p1, p2, s1, s2, v⟩ := reduce3_sorted r h2 h1 hc hb ha
       refine ⟨c1, w1, c2, w2, perm c b a (by ext; simp; tauto) c1 m1,
         perm c b a (by ext; simp; tauto) c2 m2, o, p1, p2, by linarith, by linarith, by linarith⟩)

/-- a finite list of layers with cutoffs in `[c₀, B]` reduces to two sorted layers. -/
theorem lp2 (c0 B : ℝ) (hB : c0 ≤ B) (L : List (ℝ × ℝ))
    (hL : ∀ y ∈ L, c0 ≤ y.1 ∧ y.1 ≤ B ∧ 0 ≤ y.2) :
    ∃ c1 w1 c2 w2, c0 ≤ c1 ∧ c1 ≤ c2 ∧ c2 ≤ B ∧ 0 ≤ w1 ∧ 0 ≤ w2 ∧
      w1 + w2 = (L.map Prod.snd).sum ∧ c1 * w1 + c2 * w2 = (L.map fun y => y.1 * y.2).sum ∧
      (L.map fun y => y.2 * r y.1).sum ≤ w1 * r c1 + w2 * r c2 := by
  induction L with
  | nil => exact ⟨c0, 0, c0, 0, le_rfl, le_rfl, hB, le_rfl, le_rfl, by simp, by simp, by simp⟩
  | cons y L ih =>
    obtain ⟨c1, w1, c2, w2, k1, k2, k3, k4, k5, s1, s2, v⟩ :=
      ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    obtain ⟨hy1, hy2, hy3⟩ := hL y List.mem_cons_self
    obtain ⟨d1, u1, d2, u2, m1, m2, o, p1, p2, e1, e2, e3⟩ :=
      reduce3 r (a := y.1) (b := c1) (c := c2) hy3 k4 k5
    have hm : ∀ d ∈ ({y.1, c1, c2} : Set ℝ), c0 ≤ d ∧ d ≤ B := by
      intro d hd
      simp only [mem_insert_iff, mem_singleton_iff] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨hy1, hy2⟩
      · exact ⟨k1, k2.trans k3⟩
      · exact ⟨k1.trans k2, k3⟩
    refine ⟨d1, u1, d2, u2, (hm d1 m1).1, o, (hm d2 m2).2, p1, p2, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons]; linarith
    · simp only [List.map_cons, List.sum_cons]; linarith
    · simp only [List.map_cons, List.sum_cons]; linarith

end lp

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5

/-- the revenue from type `l` of a layer menu with base layer `(c₀, w₀)` and layers `L`. -/
noncomputable def rev (c0 w0 : ℝ) (L : List (ℝ × ℝ)) (l : ℝ) : ℝ :=
  (if c0 ≤ l then c0 * w0 else 0) + (L.map fun y => if y.1 ≤ l then y.1 * y.2 else 0).sum

lemma rev_cons (c0 w0 : ℝ) (y : ℝ × ℝ) (L : List (ℝ × ℝ)) (l : ℝ) :
    rev c0 w0 (y :: L) l = rev c0 w0 L l + (if y.1 ≤ l then y.1 * y.2 else 0) := by
  simp only [rev, List.map_cons, List.sum_cons]; ring

lemma rev_full (c0 w0 : ℝ) (L : List (ℝ × ℝ)) {l : ℝ} (h0 : c0 ≤ l) (hL : ∀ y ∈ L, y.1 ≤ l) :
    rev c0 w0 L l = c0 * w0 + (L.map fun y => y.1 * y.2).sum := by
  unfold rev; rw [if_pos h0]; congr 1; congr 1
  exact List.map_congr_left fun y hy => if_pos (hL y hy)

lemma rev_nonneg {c0 w0 : ℝ} {L : List (ℝ × ℝ)} (h0 : 0 ≤ c0 * w0)
    (hL : ∀ y ∈ L, 0 ≤ y.1 ∧ 0 ≤ y.2) (l : ℝ) : 0 ≤ rev c0 w0 L l := by
  induction L with
  | nil => simp only [rev, List.map_nil, List.sum_nil, add_zero]; split_ifs <;> linarith
  | cons y L ih =>
    rw [rev_cons]
    have := ih fun z hz => hL z (List.mem_cons_of_mem _ hz)
    have hy := hL y List.mem_cons_self
    have : 0 ≤ (if y.1 ≤ l then y.1 * y.2 else 0) := by
      split_ifs
      · exact mul_nonneg hy.1 hy.2
      · exact le_rfl
    linarith

lemma ite_int (F : Measure ℝ) [IsFiniteMeasure F] (c a : ℝ) :
    Integrable (fun l => if c ≤ l then a else 0) F ∧
      ∫ l, (if c ≤ l then a else 0) ∂F = a * F.real (Ici c) := by
  have e : (fun l => if c ≤ l then a else 0) = (Ici c).indicator (fun _ => a) := by
    funext l; simp [indicator, mem_Ici]
  rw [e]
  exact ⟨(integrable_const a).indicator measurableSet_Ici,
    by rw [integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]⟩

lemma rev_int (F : Measure ℝ) [IsFiniteMeasure F] (c0 w0 : ℝ) (L : List (ℝ × ℝ)) :
    Integrable (rev c0 w0 L) F ∧ ∫ l, rev c0 w0 L l ∂F =
      c0 * w0 * F.real (Ici c0) + (L.map fun y => y.1 * y.2 * F.real (Ici y.1)).sum := by
  induction L with
  | nil =>
    rw [show rev c0 w0 [] = fun l => if c0 ≤ l then c0 * w0 else 0 from by funext l; simp [rev]]
    simpa using ite_int F c0 (c0 * w0)
  | cons y L ih =>
    have hy := ite_int F y.1 (y.1 * y.2)
    have e : rev c0 w0 (y :: L) = fun l => rev c0 w0 L l + (if y.1 ≤ l then y.1 * y.2 else 0) := by
      funext l; exact rev_cons c0 w0 y L l
    rw [e]
    refine ⟨ih.1.add hy.1, ?_⟩
    rw [integral_add ih.1 hy.1, ih.2, hy.2]
    simp only [List.map_cons, List.sum_cons]; ring

section grid
variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] (hG : G stateSpaceᶜ = 0)
variable {Λ : Set ℝ} (hΛ01 : ∀ l ∈ Λ, 0 < l ∧ l < 1) (p I : ℝ → ℝ)

/-- the reduced data of an admissible screening mechanism. -/
structure RD (G : Measure ℝ) (Λ : Set ℝ) (p I : ℝ → ℝ) : Prop where
  ic : ∀ l ∈ Λ, ∀ l' ∈ Λ, l * p l' - I l' ≤ l * p l - I l
  ir : ∀ l ∈ Λ, I l ≤ l * p l
  p0 : ∀ l ∈ Λ, 0 ≤ p l
  p1 : ∀ l ∈ Λ, p l ≤ 1
  fsb : ∀ l ∈ Λ, I l ≤ Vf G (p l)
  ip : ∀ l ∈ Λ, 0 < p l → 0 ≤ I l ∧ priorMean G ≤ I l
  z : ∀ l ∈ Λ, p l = 0 → I l = 0

variable {p I} (hR : RD G Λ p I)
include hΛ01 hR

lemma RD.I_nonneg {l : ℝ} (hl : l ∈ Λ) : 0 ≤ I l := by
  rcases eq_or_lt_of_le (hR.p0 l hl) with h | h
  · rw [hR.z l hl h.symm]
  · exact (hR.ip l hl h).1

lemma RD.I_le_one {l : ℝ} (hl : l ∈ Λ) : I l ≤ 1 := by
  have := hR.ir l hl; have := hR.p0 l hl; have := hR.p1 l hl; have := hΛ01 l hl
  nlinarith

/-- the layers of a finite set of launched types. -/
lemma layers (T : Finset ℝ) : (∀ g ∈ T, g ∈ Λ ∧ 0 < p g) → T.Nonempty →
    ∃ m ∈ T, (∀ g ∈ T, g ≤ m) ∧ ∃ (c0 w0 : ℝ) (L : List (ℝ × ℝ)), 0 ≤ c0 ∧ 0 ≤ w0 ∧
      priorMean G ≤ c0 * w0 ∧ c0 ≤ m ∧ (∀ y ∈ L, c0 ≤ y.1 ∧ y.1 ≤ m ∧ 0 ≤ y.2) ∧
      w0 + (L.map Prod.snd).sum = p m ∧ c0 * w0 + (L.map fun y => y.1 * y.2).sum = I m ∧
      ∀ g ∈ T, ∀ l, g ≤ l → I g ≤ rev c0 w0 L l := by
  classical
  induction T using Finset.induction_on_max with
  | empty => intro _ h; exact absurd h Finset.not_nonempty_empty
  | insert a s has ih =>
    intro hT _
    have ha := hT a (Finset.mem_insert_self a s)
    have hal := hΛ01 a ha.1
    rcases s.eq_empty_or_nonempty with hs | hs
    · subst hs
      have hI := hR.ip a ha.1 ha.2
      refine ⟨a, Finset.mem_insert_self a ∅, fun g hg => by simp at hg; rw [hg], I a / p a, p a, [],
        div_nonneg hI.1 ha.2.le, ha.2.le, ?_, ?_, by simp, by simp, by simp; exact div_mul_cancel₀ _ ha.2.ne', ?_⟩
      · rw [div_mul_cancel₀ _ ha.2.ne']; exact hI.2
      · rw [div_le_iff₀ ha.2]; exact hR.ir a ha.1
      · intro g hg l hgl
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hg
        subst hg
        have hc : I g / p g ≤ l := (div_le_iff₀ ha.2 |>.mpr (hR.ir g ha.1)).trans hgl
        rw [rev, if_pos hc]; simp; rw [div_mul_cancel₀ _ ha.2.ne']
    obtain ⟨b, hb, hbmax, c0, w0, L, k0, k1, k2, k3, k4, k5, k6, k7⟩ :=
      ih (fun g hg => hT g (Finset.mem_insert_of_mem hg)) hs
    have hbΛ := (hT b (Finset.mem_insert_of_mem hb)).1
    have hbl := hΛ01 b hbΛ
    have hba : b < a := has b hb
    have ic1 := hR.ic b hbΛ a ha.1
    have ic2 := hR.ic a ha.1 b hbΛ
    set w := p a - p b
    have hw : 0 ≤ w := by
      by_contra hc; push Not at hc
      nlinarith
    set c := if 0 < w then (I a - I b) / w else a
    have hcw : c * w = I a - I b := by
      by_cases h : 0 < w
      · simp only [c, if_pos h]; field_simp
      · have h0 : w = 0 := le_antisymm (not_lt.mp h) hw
        have e : p a = p b := by simp only [w] at h0; linarith
        rw [h0, mul_zero]; rw [e] at ic1 ic2; linarith
    have hcb : b ≤ c ∧ c ≤ a := by
      by_cases h : 0 < w
      · simp only [c, if_pos h]
        constructor
        · rw [le_div_iff₀ h]; simp only [w]; linarith
        · rw [div_le_iff₀ h]; simp only [w]; linarith
      · simp only [c, if_neg h]; exact ⟨hba.le, le_rfl⟩
    refine ⟨a, Finset.mem_insert_self a s, ?_, c0, w0, (c, w) :: L, k0, k1, k2,
      k3.trans hba.le, ?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with h | h
      · rw [h]
      · exact (has g h).le
    · intro y hy
      rcases List.mem_cons.mp hy with h | h
      · rw [h]; exact ⟨k3.trans hcb.1, hcb.2, hw⟩
      · have := k4 y h; exact ⟨this.1, this.2.1.trans hba.le, this.2.2⟩
    · simp only [List.map_cons, List.sum_cons]; simp only [w] at k5 ⊢; linarith
    · simp only [List.map_cons, List.sum_cons]; linarith
    · intro g hg l hgl
      rw [rev_cons]
      rcases Finset.mem_insert.mp hg with h | h
      · subst h
        rw [rev_full c0 w0 L (k3.trans (hba.le.trans hgl))
          (fun y hy => (k4 y hy).2.1.trans (hba.le.trans hgl)), if_pos (hcb.2.trans hgl), hcw, k6]
        linarith
      · have := k7 g h l hgl
        have : 0 ≤ (if c ≤ l then c * w else 0) := by
          split_ifs
          · exact mul_nonneg (hbl.1.le.trans hcb.1) hw
          · exact le_rfl
        linarith

omit hR in
/-- a single level set: a point `g` that is below every point of `S` off a small set. -/
lemma low_point (F : Measure ℝ) [IsFiniteMeasure F] {S : Set ℝ} (hS : S ⊆ Λ) (hne : S.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g ∈ S, ∃ U : Set ℝ, MeasurableSet U ∧ F.real U ≤ δ ∧ ∀ l ∈ S, l ∉ U → g ≤ l := by
  have hbdd : BddBelow S := ⟨0, fun l hl => (hΛ01 l (hS hl)).1.le⟩
  set a := sInf S
  have ha : ∀ l ∈ S, a ≤ l := fun l hl => csInf_le hbdd hl
  by_cases haS : a ∈ S
  · exact ⟨a, haS, ∅, MeasurableSet.empty, by simp; exact hδ.le, fun l hl _ => ha l hl⟩
  set s : ℕ → Set ℝ := fun n => Ioo a (a + 1 / ((n:ℝ) + 1))
  have hanti : Antitone s := by
    intro n m hnm
    apply Ioo_subset_Ioo le_rfl
    have : (1:ℝ) / ((m:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
    linarith
  have hint : (⋂ n, s n) = ∅ := by
    ext x; simp only [s, mem_iInter, mem_Ioo, mem_empty_iff_false, iff_false, not_forall]
    by_cases hx : a < x
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, fun h => by linarith [h.2]⟩
    · exact ⟨0, fun h => hx h.1⟩
  have ht := tendsto_measure_iInter_atTop (μ := F) (fun n => measurableSet_Ioo.nullMeasurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hint, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ENNReal.ofReal δ by
    simp [hδ]))).exists
  have hpos : 0 < 1 / ((n:ℝ) + 1) := by positivity
  obtain ⟨g, hgS, hg⟩ := exists_lt_of_csInf_lt hne (show a < a + 1 / ((n:ℝ) + 1) by linarith)
  refine ⟨g, hgS, s n, measurableSet_Ioo, ?_, ?_⟩
  · rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hδ.le hn.le
  · intro l hl hlU
    by_contra hc; push Not at hc
    have hal : a < l := lt_of_le_of_ne (ha l hl) (fun h => haS (h ▸ hl))
    exact hlU ⟨hal, hc.trans hg⟩

/-- the grid: finitely many launched types that approximate `I` from below off a small set. -/
lemma grid (F : Measure ℝ) [IsFiniteMeasure F] {N : ℕ} (hN : 0 < N) :
    ∃ T : Finset ℝ, (∀ g ∈ T, g ∈ Λ ∧ 0 < p g) ∧ ∃ B : Set ℝ, MeasurableSet B ∧
      F.real B ≤ 1 / N ∧ ∀ l ∈ Λ, l ∉ B → 1 / (N:ℝ) ≤ I l →
        ∃ g ∈ T, g ≤ l ∧ I l - 1 / N ≤ I g := by
  classical
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  set S : ℕ → Set ℝ := fun k => {l | l ∈ Λ ∧ ((k:ℝ) + 1) / N ≤ I l}
  have hper : ∀ k : ℕ, ∃ g : ℝ, ∃ U : Set ℝ, MeasurableSet U ∧ F.real U ≤ 1 / ((N:ℝ) * N) ∧
      ((S k).Nonempty → g ∈ S k ∧ ∀ l ∈ S k, l ∉ U → g ≤ l) := by
    intro k
    by_cases hne : (S k).Nonempty
    · obtain ⟨g, hg, U, hU, hFU, hgl⟩ := low_point hΛ01 F (fun l hl => hl.1) hne
        (show (0:ℝ) < 1 / ((N:ℝ) * N) by positivity)
      exact ⟨g, U, hU, hFU, fun _ => ⟨hg, hgl⟩⟩
    · exact ⟨0, ∅, MeasurableSet.empty, by rw [measureReal_empty]; positivity, fun h => absurd h hne⟩
  choose gk Uk hUm hUF hgk using hper
  set K := (Finset.range N).filter fun k => (S k).Nonempty
  refine ⟨K.image gk, ?_, ⋃ k ∈ Finset.range N, Uk k, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
    have hk' := (Finset.mem_filter.mp hk).2
    obtain ⟨⟨hgΛ, hgI⟩, _⟩ := hgk k hk'
    refine ⟨hgΛ, ?_⟩
    by_contra hc; push Not at hc
    have hp0 : p (gk k) = 0 := le_antisymm hc (hR.p0 _ hgΛ)
    rw [hR.z _ hgΛ hp0] at hgI
    have : 0 < ((k:ℝ) + 1) / N := by positivity
    linarith
  · exact Finset.measurableSet_biUnion _ fun k _ => hUm k
  · calc F.real (⋃ k ∈ Finset.range N, Uk k) ≤ ∑ k ∈ Finset.range N, F.real (Uk k) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, 1 / ((N:ℝ) * N) := Finset.sum_le_sum fun k _ => hUF k
      _ = 1 / N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  · intro l hl hlB hI
    have hI1 := hR.I_le_one hΛ01 hl
    set n := ⌊(N:ℝ) * I l⌋₊
    have hn1 : 1 ≤ n := by
      apply Nat.le_floor; push_cast
      rw [div_le_iff₀ hNr] at hI; linarith
    have hnN : n ≤ N := by
      apply Nat.floor_le_of_le
      nlinarith
    have hfl : (n:ℝ) ≤ N * I l := Nat.floor_le (mul_nonneg hNr.le (hR.I_nonneg hΛ01 hl))
    have hfl2 : N * I l < n + 1 := Nat.lt_floor_add_one _
    set k := n - 1
    have hk : (k:ℝ) + 1 = n := by
      simp only [k]; rw [Nat.cast_sub hn1]; simp
    have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    have hlS : l ∈ S k := ⟨hl, by rw [hk, div_le_iff₀ hNr]; linarith⟩
    obtain ⟨hgS, hgl⟩ := hgk k ⟨l, hlS⟩
    have hlU : l ∉ Uk k := fun h => hlB (Set.mem_biUnion hkN h)
    refine ⟨gk k, Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨hkN, ⟨l, hlS⟩⟩, rfl⟩,
      hgl l hlS hlU, ?_⟩
    have := hgS.2
    rw [hk] at this
    have e : I l - 1 / N < n / N := by
      have : I l - 1 / N = ((N:ℝ) * I l - 1) / N := by field_simp
      rw [this, div_lt_div_iff_of_pos_right hNr]; linarith
    linarith

end grid

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5

section bound
variable {G : Measure ℝ} [IsProbabilityMeasure G] [NullSingletonClass G] (hG : G stateSpaceᶜ = 0)
variable {Λ : Set ℝ} (hΛ01 : ∀ l ∈ Λ, 0 < l ∧ l < 1) {p I : ℝ → ℝ} (hR : RD G Λ p I)
variable (F : Measure ℝ) [IsProbabilityMeasure F] (hFΛ : F Λᶜ = 0) (hI : AEStronglyMeasurable I F)
include hG hΛ01 hR hFΛ hI

lemma lval_nonneg {x : Fin 6 → ℝ} (hx : x ∈ Feas G) : 0 ≤ lval F x := by
  rw [mem_Feas] at hx
  obtain ⟨h0, h01, h12, _, h3, h4, h5, _⟩ := hx
  unfold lval
  have a := measureReal_nonneg (μ := F) (s := Ici (x 0))
  have b := measureReal_nonneg (μ := F) (s := Ici (x 1))
  have c := measureReal_nonneg (μ := F) (s := Ici (x 2))
  have := mul_nonneg (mul_nonneg h0 h3) a
  have := mul_nonneg (mul_nonneg (h0.trans h01) h4) b
  have := mul_nonneg (mul_nonneg ((h0.trans h01).trans h12) h5) c
  linarith

theorem approx {N : ℕ} (hN : 0 < N) :
    ∃ x ∈ Feas G, ∫ l, I l ∂F ≤ lval F x + 2 / N := by
  obtain ⟨T, hT, B, hBm, hFB, hgrid⟩ := grid hΛ01 hR F hN
  have hΛae : ∀ᵐ l ∂F, l ∈ Λ := by rw [ae_iff]; exact hFΛ
  have hIint : Integrable I F := Integrable.of_bound hI 1 (by
    filter_upwards [hΛae] with l hl
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hR.I_nonneg hΛ01 hl], hR.I_le_one hΛ01 hl⟩)
  set e : ℝ := 1 / N
  have hBi : Integrable (B.indicator fun _ => (1:ℝ)) F := (integrable_const 1).indicator hBm
  have hBint : ∫ l, B.indicator (fun _ => (1:ℝ)) l ∂F = F.real B := by
    rw [integral_indicator_const _ hBm, smul_eq_mul, mul_one]
  have hind : ∀ l, 0 ≤ B.indicator (fun _ => (1:ℝ)) l := fun l => indicator_nonneg (fun _ _ => zero_le_one) l
  have hind1 : ∀ l ∈ B, B.indicator (fun _ => (1:ℝ)) l = 1 := fun l hl => indicator_of_mem hl _
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · obtain ⟨x, hx⟩ := Feas_ne hG
    refine ⟨x, hx, ?_⟩
    have hle : ∫ l, I l ∂F ≤ ∫ l, (e + B.indicator (fun _ => (1:ℝ)) l) ∂F := by
      apply integral_mono_ae hIint ((integrable_const e).add hBi)
      filter_upwards [hΛae] with l hl
      simp only [Pi.add_apply]
      by_cases hlB : l ∈ B
      · rw [hind1 l hlB]; have := hR.I_le_one hΛ01 hl
        have : 0 ≤ e := by positivity
        linarith
      · by_cases hIe : e ≤ I l
        · obtain ⟨g, hg, _⟩ := hgrid l hl hlB hIe
          rw [hTe] at hg; exact absurd hg (Finset.notMem_empty g)
        · have := hind l; linarith
    rw [integral_add (integrable_const e) hBi, integral_const, hBint, probReal_univ,
      smul_eq_mul, one_mul] at hle
    have := lval_nonneg hG hΛ01 hR F hFΛ hI hx
    have : (2:ℝ) / N = e + e := by simp only [e]; ring
    linarith
  obtain ⟨m, hmT, hmax, c0, w0, L, k0, k1, k2, k3, k4, k5, k6, k7⟩ :=
    layers hΛ01 hR T hT hTne
  have hmΛ := (hT m hmT).1
  have hm1 := (hΛ01 m hmΛ).2
  set r : ℝ → ℝ := fun c => c * F.real (Ici c)
  obtain ⟨c1, w1, c2, w2, j0, j1, j2, j3, j4, j5, j6, j7⟩ := lp2 r c0 m k3 L k4
  set x : Fin 6 → ℝ := ![c0, c1, c2, w0, w1, w2]
  have hx : x ∈ Feas G := by
    rw [mem_Feas]
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hp1 := hR.p1 m hmΛ
    have hp0 := hR.p0 m hmΛ
    refine ⟨k0, j0, j1, by linarith, k1, j3, j4, by linarith, k2, ?_⟩
    rw [Vc_eq G (by linarith) (by linarith), show w0 + w1 + w2 = p m by linarith]
    have := hR.fsb m hmΛ
    linarith
  refine ⟨x, hx, ?_⟩
  have hrev := rev_int F c0 w0 L
  have hrev0 : ∀ l, 0 ≤ rev c0 w0 L l :=
    rev_nonneg (mul_nonneg k0 k1) (fun y hy => ⟨k0.trans (k4 y hy).1, (k4 y hy).2.2⟩)
  have hle : ∫ l, I l ∂F ≤ ∫ l, (rev c0 w0 L l + e + B.indicator (fun _ => (1:ℝ)) l) ∂F := by
    apply integral_mono_ae hIint ((hrev.1.add (integrable_const e)).add hBi)
    filter_upwards [hΛae] with l hl
    simp only [Pi.add_apply]
    have he : 0 ≤ e := by positivity
    by_cases hlB : l ∈ B
    · rw [hind1 l hlB]; have := hR.I_le_one hΛ01 hl; have := hrev0 l
      linarith
    · have := hind l
      by_cases hIe : e ≤ I l
      · obtain ⟨g, hg, hgl, hIg⟩ := hgrid l hl hlB hIe
        have := k7 g hg l hgl
        linarith
      · have := hrev0 l; linarith
  have i1 : Integrable (fun l => rev c0 w0 L l + e) F := hrev.1.add (integrable_const e)
  rw [integral_add i1 hBi, integral_add hrev.1 (integrable_const e),
    integral_const, hBint, probReal_univ, smul_eq_mul, one_mul, hrev.2] at hle
  have hsum : (L.map fun y => y.1 * y.2 * F.real (Ici y.1)).sum = (L.map fun y => y.2 * r y.1).sum := by
    congr 1; apply List.map_congr_left; intro y _; simp only [r]; ring
  have hval : lval F x = c0 * w0 * F.real (Ici c0) + w1 * r c1 + w2 * r c2 := by
    simp only [lval, x, r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have : (2:ℝ) / N = e + e := by simp only [e]; ring
  rw [hval]
  linarith

theorem bound_opt {xs : Fin 6 → ℝ} (hopt : ∀ y ∈ Feas G, lval F y ≤ lval F xs) :
    ∫ l, I l ∂F ≤ lval F xs := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
  obtain ⟨x, hx, hle⟩ := approx hG hΛ01 hR F hFΛ hI (N := n + 1) (Nat.succ_pos n)
  have := hopt x hx
  have e : (2:ℝ) / ((n + 1 : ℕ) : ℝ) = 2 * (1 / ((n:ℝ) + 1)) := by push_cast; ring
  rw [e] at hle
  linarith

end bound

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open PostLib L2

/-- the accepted proposals of the outcome assigned to `l`. -/
def Aset (M : Mechanism) (l : ℝ) : Set Posterior := {ψ | ψ ∈ M.P l ∧ mt ψ ≤ l}

/-- the launch probability of type `l`. -/
noncomputable def pR (M : Mechanism) (l : ℝ) : ℝ := (M.τ l).real (Aset M l)

/-- the principal's payoff from type `l`, `∫_{A_l} μ dτ_l`. -/
noncomputable def IR (M : Mechanism) (l : ℝ) : ℝ := ∫ ψ in Aset M l, mt ψ ∂(M.τ l)

variable (E : Env) (hE : E.Standing) (h5 : E.IsSec5)

section red
variable {M : Mechanism} (hM : M.IsAdmissible E)
include hE h5 hM

lemma A_meas {l : ℝ} (hl : l ∈ E.Λ) : MeasurableSet (Aset M l) :=
  (hM.1 l hl).2.1.inter (measurableSet_le mt_meas measurable_const)

lemma good_ae {l : ℝ} (hl : l ∈ E.Λ) :
    ∀ᵐ ψ ∂(M.τ l), ψ ∈ realizable (M.τ l) ∧ (ψ : Measure ℝ) stateSpaceᶜ = 0 := by
  have := hE.G_prob
  have hτ := (hM.1 l hl).1
  have := hτ.1
  exact (realizable_ae _).and (ae_post_Θ hτ hE.G_supp)

lemma mt_int (l : ℝ) [IsFiniteMeasure (M.τ l)] : Integrable mt (M.τ l) :=
  Integrable.of_bound mt_meas.aestronglyMeasurable 1
    (ae_of_all _ fun ψ => by rw [Real.norm_eq_abs]; exact mt_bdd ψ)

lemma pp_eq {l : ℝ} (hl : l ∈ E.Λ) : M.principalPayoff E l = IR M l := by
  have hA := A_meas E hE h5 hM hl
  unfold Mechanism.principalPayoff valueWith IR
  rw [← integral_indicator hA]
  apply integral_congr_ae
  filter_upwards [good_ae E hE h5 hM hl] with ψ hψ
  simp only [onPath]
  by_cases hP : ψ ∈ M.P l
  · rw [indicator_of_mem hP]
    simp only [knownTypeAccept, m_eq E h5 ψ hψ.2, g_eq E h5 ψ hψ.2 hl]
    by_cases hle : mt ψ ≤ l
    · rw [indicator_of_mem (show ψ ∈ Aset M l from ⟨hP, hle⟩), if_pos (by linarith), mul_one]
    · rw [indicator_of_notMem (show ψ ∉ Aset M l from fun h => hle h.2), if_neg (by linarith),
        mul_zero]
  · rw [indicator_of_notMem hP, indicator_of_notMem (show ψ ∉ Aset M l from fun h => hP h.1)]

/-- the agent's payoff, rewritten through posterior means. -/
lemma ap_eq {t l : ℝ} (ht : t ∈ E.Λ) (hl : l ∈ E.Λ) :
    M.agentPayoff E t l = ∫ ψ, (M.P l).indicator (fun ψ => max (t - mt ψ) 0) ψ ∂(M.τ l) := by
  unfold Mechanism.agentPayoff
  apply integral_congr_ae
  filter_upwards [good_ae E hE h5 hM hl] with ψ hψ
  by_cases hP : ψ ∈ M.P l
  · rw [indicator_of_mem hP, indicator_of_mem hP, g_eq E h5 ψ hψ.2 ht]
  · rw [indicator_of_notMem hP, indicator_of_notMem hP]

lemma A_int {t l : ℝ} (hl : l ∈ E.Λ) [IsFiniteMeasure (M.τ l)] :
    ∫ ψ, (Aset M l).indicator (fun ψ => t - mt ψ) ψ ∂(M.τ l) = t * pR M l - IR M l := by
  rw [integral_indicator (A_meas E hE h5 hM hl), integral_sub (integrable_const t).integrableOn
    (mt_int E hE h5 hM l).integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
  rfl

lemma ap_ge {t l : ℝ} (ht : t ∈ E.Λ) (hl : l ∈ E.Λ) :
    t * pR M l - IR M l ≤ M.agentPayoff E t l := by
  have hτ := (hM.1 l hl).1
  have := hτ.1
  rw [ap_eq E hE h5 hM ht hl, ← A_int E hE h5 hM hl]
  have hPm := (hM.1 l hl).2.1
  have hf : Measurable fun ψ => max (t - mt ψ) 0 :=
    (measurable_const.sub mt_meas).max measurable_const
  apply integral_mono
  · exact Integrable.of_bound ((measurable_const.sub mt_meas).indicator
      (A_meas E hE h5 hM hl)).aestronglyMeasurable (|t| + 1) (ae_of_all _ fun ψ => by
        rw [Real.norm_eq_abs]
        by_cases h : ψ ∈ Aset M l
        · rw [indicator_of_mem h]
          have := mt_bdd ψ; rw [abs_le] at this ⊢
          constructor <;> linarith [abs_nonneg t, le_abs_self t, neg_abs_le t]
        · rw [indicator_of_notMem h]; simp; positivity)
  · exact Integrable.of_bound (hf.indicator hPm).aestronglyMeasurable (|t| + 1)
      (ae_of_all _ fun ψ => by
        rw [Real.norm_eq_abs]
        by_cases h : ψ ∈ M.P l
        · rw [indicator_of_mem h, abs_of_nonneg (le_max_right _ _)]
          have := mt_bdd ψ; rw [abs_le] at this
          apply max_le _ (by positivity)
          linarith [le_abs_self t]
        · rw [indicator_of_notMem h]; simp; positivity)
  · intro ψ
    by_cases hA : ψ ∈ Aset M l
    · rw [indicator_of_mem hA, indicator_of_mem hA.1]; exact le_max_left _ _
    · rw [indicator_of_notMem hA]
      by_cases hP : ψ ∈ M.P l
      · rw [indicator_of_mem hP]; exact le_max_right _ _
      · rw [indicator_of_notMem hP]

lemma ap_self {l : ℝ} (hl : l ∈ E.Λ) : M.agentPayoff E l l = l * pR M l - IR M l := by
  have hτ := (hM.1 l hl).1
  have := hτ.1
  rw [ap_eq E hE h5 hM hl hl, ← A_int E hE h5 hM hl]
  congr 1; funext ψ
  by_cases hP : ψ ∈ M.P l
  · rw [indicator_of_mem hP]
    by_cases hle : mt ψ ≤ l
    · rw [indicator_of_mem (show ψ ∈ Aset M l from ⟨hP, hle⟩), max_eq_left (by linarith)]
    · rw [indicator_of_notMem (show ψ ∉ Aset M l from fun h => hle h.2), max_eq_right (by linarith)]
  · rw [indicator_of_notMem hP, indicator_of_notMem (show ψ ∉ Aset M l from fun h => hP h.1)]

lemma ap_nonneg {t l : ℝ} (ht : t ∈ E.Λ) (hl : l ∈ E.Λ) : 0 ≤ M.agentPayoff E t l := by
  rw [ap_eq E hE h5 hM ht hl]
  apply integral_nonneg
  intro ψ
  by_cases hP : ψ ∈ M.P l
  · rw [indicator_of_mem hP]; exact le_max_right _ _
  · rw [indicator_of_notMem hP]; simp

lemma fsb_red {l : ℝ} (hl : l ∈ E.Λ) : IR M l ≤ Vf E.G (pR M l) := by
  have := hE.G_prob
  have : NullSingletonClass E.G := ⟨fun _ => hE.G_density Real.volume_singleton⟩
  have hτ := (hM.1 l hl).1
  have := hτ.1
  have h1 := pool_int (M.τ l) (Aset M l) id_meas id_bdd
  have hle : pool (M.τ l) (Aset M l) ≤ E.G := by
    have := pool_le (M.τ l) (Aset M l); rwa [pool_eq_G hτ] at this
  have hb := bath_meas hE.G_supp hle
  rw [h1] at hb
  have hu : (pool (M.τ l) (Aset M l)).real univ = pR M l := by
    rw [measureReal_def, pool_univ]; rfl
  rw [hu] at hb
  exact hb

lemma ip_red {l : ℝ} (hl : l ∈ E.Λ) (hp : 0 < pR M l) :
    0 ≤ IR M l ∧ priorMean E.G ≤ IR M l := by
  have := hE.G_prob
  obtain ⟨hτ, hPm, htr⟩ := hM.1 l hl
  have := hτ.1
  have hA := A_meas E hE h5 hM hl
  have hgood := good_ae E hE h5 hM hl
  have hl0 : 0 < l := h5.2.2 l hl
  have hτA : M.τ l (Aset M l) ≠ 0 := fun h => by
    simp [pR, measureReal_def, h] at hp
  obtain ⟨ψs, ⟨hPs, hms⟩, hRs, hΘs⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hτA (ae_restrict_of_ae hgood)
  have hqs : knownTypeAccept E l ψs = 1 := by
    simp [knownTypeAccept, g_eq E h5 ψs hΘs hl, hms]
  -- off `A`, posterior means are nonpositive
  have hoff : ∀ ψ, ψ ∈ realizable (M.τ l) → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∉ Aset M l →
      mt ψ ≤ 0 := by
    intro ψ hR hΘ hnA
    by_cases hP : ψ ∈ M.P l
    · have hgt : l < mt ψ := by by_contra hc; exact hnA ⟨hP, not_lt.mp hc⟩
      have hm : 0 < meanPayoff E.u ψ := by rw [m_eq E h5 ψ hΘ]; linarith
      have := gtr3 htr hR hP hm hRs hPs
      rw [hqs] at this
      have : 0 ≤ agentGain E.v l ψ := by
        by_contra hc; simp [knownTypeAccept, hc] at this; linarith
      rw [g_eq E h5 ψ hΘ hl] at this; linarith
    · have := gtr4 htr hR hP hRs hPs
      rw [hqs, mul_one, m_eq E h5 ψ hΘ] at this; exact this
  -- on `A`, posterior means are nonnegative
  have hon : ∀ ψ, ψ ∈ realizable (M.τ l) → (ψ : Measure ℝ) stateSpaceᶜ = 0 → ψ ∈ Aset M l →
      0 ≤ mt ψ := by
    intro ψ hR hΘ hA'
    have := htr ψ hR ψ hR
    simp only [deviation, onPath, indicator_of_mem hA'.1] at this
    have h2 := (le_max_left _ _).trans this
    have hq : knownTypeAccept E l ψ = 1 := by
      simp [knownTypeAccept, g_eq E h5 ψ hΘ hl, hA'.2]
    rw [hq, mul_one, m_eq E h5 ψ hΘ] at h2; exact h2
  have hint := mt_int E hE h5 hM l
  constructor
  · apply setIntegral_nonneg_ae hA
    filter_upwards [hgood] with ψ hg hψA using hon ψ hg.1 hg.2 hψA
  · have hb := bary E hE hτ
    rw [← integral_add_compl hA hint] at hb
    have : ∫ ψ in (Aset M l)ᶜ, mt ψ ∂(M.τ l) ≤ 0 := by
      apply setIntegral_nonpos_ae hA.compl
      filter_upwards [hgood] with ψ hg hψA using hoff ψ hg.1 hg.2 hψA
    unfold IR; linarith

theorem rd : RD E.G E.Λ (pR M) (IR M) where
  ic := fun l hl l' hl' =>
    (ap_ge E hE h5 hM hl hl').trans ((hM.2.1 l hl l' hl').trans (ap_self E hE h5 hM hl).le)
  ir := fun l hl => by
    have := ap_nonneg E hE h5 hM hl hl; rw [ap_self E hE h5 hM hl] at this; linarith
  p0 := fun _ _ => measureReal_nonneg
  p1 := fun l hl => by
    have := (hM.1 l hl).1.1
    exact measureReal_le_one
  fsb := fun l hl => fsb_red E hE h5 hM hl
  ip := fun l hl hp => ip_red E hE h5 hM hl hp
  z := fun l hl hp => by
    have := (hM.1 l hl).1.1
    unfold IR
    apply setIntegral_measure_zero
    exact (measureReal_eq_zero_iff).mp hp

lemma value_eq : M.value E = ∫ l, IR M l ∂E.F := by
  have hΛ : ∀ᵐ l ∂E.F, l ∈ E.Λ := by rw [ae_iff]; exact hE.F_supp
  unfold Mechanism.value
  apply integral_congr_ae
  filter_upwards [hΛ] with l hl using pp_eq E hE h5 hM hl

lemma IR_aesm : AEStronglyMeasurable (IR M) E.F := by
  have hΛ : ∀ᵐ l ∂E.F, l ∈ E.Λ := by rw [ae_iff]; exact hE.F_supp
  refine hM.2.2.congr ?_
  filter_upwards [hΛ] with l hl using pp_eq E hE h5 hM hl

end red

end T5
end UnanimousConsent

namespace UnanimousConsent
namespace T5
open PostLib L2

theorem part_b (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    (hF : 0 < E.F (Ici (priorMean E.G))) :
    ∃ M : Mechanism, M.IsOptimal E ∧
      ∃ (t : ℝ) (I : Finset (ℝ × ℝ)), I.card ≤ 2 ∧ (∀ ab ∈ I, ab.1 < ab.2) ∧
        (∃ l ∈ E.Λ, M.τ l = detTest E.G (thresholdSet t)) ∧
        ∀ l ∈ E.Λ, ∃ Θ₁ : Set ℝ,
          (Θ₁ = thresholdSet t ∨ ∃ ab ∈ I, Θ₁ = intervalSet ab.1 ab.2) ∧
          M.τ l = detTest E.G Θ₁ ∧ M.P l ⊆ {condPost E.G Θ₁} := by
  classical
  have := hE.G_prob
  have := hE.F_prob
  have : NullSingletonClass E.G := ⟨fun _ => hE.G_density Real.volume_singleton⟩
  have hG := hE.G_supp
  have hΛ01 : ∀ l ∈ E.Λ, 0 < l ∧ l < 1 := by
    intro l hl
    refine ⟨h5.2.2 l hl, ?_⟩
    obtain ⟨θ, hθ, hv⟩ := hE.v_neg l hl
    rw [h5.2.1 θ hθ l hl] at hv
    linarith [hθ.2]
  have hΛne : E.Λ.Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty] at hc
    have := hE.F_supp
    rw [hc, compl_empty, measure_univ] at this
    exact one_ne_zero this
  obtain ⟨x0, hx0, hopt0⟩ := exists_opt hG E.F
  obtain ⟨y, hy, hxy, hbind, l₀, hl₀, hl₀y⟩ := normalize hG E.F hΛne hE.F_supp hx0
  have hopt : ∀ z ∈ Feas E.G, lval E.F z ≤ lval E.F y := fun z hz => (hopt0 z hz).trans hxy
  have hy' := hy
  rw [mem_Feas] at hy'
  obtain ⟨b0, b1, b2, b3, a0, a1, a2, hs, ipm, _⟩ := hy'
  obtain ⟨t, u0, v0, u1, v1, huv0, huv1, hL⟩ := impl hG b0 b1 b2 a0 a1 a2 hs
    (mul_nonneg b0 a0) ipm hbind
  set M := lmech E.G (y 0) (y 1) (y 2) (intervalSet u0 v0) (intervalSet u1 v1) (thresholdSet t)
  have hadm := lm_adm E hL hE h5
  refine ⟨M, ⟨hadm, fun M' hM' => ?_⟩, t, {(u0, v0), (u1, v1)}, ?_, ?_, ?_, ?_⟩
  · rw [lm_value E hL hE h5, value_eq E hE h5 hM']
    have hb := bound_opt hG hΛ01 (rd E hE h5 hM') E.F hE.F_supp (IR_aesm E hE h5 hM') hopt
    unfold lval at hb
    linarith
  · exact Finset.card_le_two
  · intro ab hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at hab
    rcases hab with rfl | rfl
    · exact huv0
    · exact huv1
  · refine ⟨l₀, hl₀, ?_⟩
    simp only [M, lmech]
    rcases hl₀y with h | h
    · rw [if_pos h]
    · rw [if_neg (not_lt.mpr (b1.trans (b2.trans h))), if_neg (not_lt.mpr (b2.trans h)),
        if_neg (not_lt.mpr h)]
  · intro l _
    simp only [M, lmech]
    by_cases h0 : l < y 0
    · exact ⟨thresholdSet t, Or.inl rfl, by rw [if_pos h0], by rw [if_pos h0]; exact empty_subset _⟩
    by_cases h1 : l < y 1
    · refine ⟨intervalSet u0 v0, Or.inr ⟨(u0, v0), by simp, rfl⟩, by rw [if_neg h0, if_pos h1], ?_⟩
      rw [if_neg h0, if_pos h1]; exact pset_sub _ _
    by_cases h2 : l < y 2
    · refine ⟨intervalSet u1 v1, Or.inr ⟨(u1, v1), by simp, rfl⟩,
        by rw [if_neg h0, if_neg h1, if_pos h2], ?_⟩
      rw [if_neg h0, if_neg h1, if_pos h2]; exact pset_sub _ _
    · refine ⟨thresholdSet t, Or.inl rfl, by rw [if_neg h0, if_neg h1, if_neg h2], ?_⟩
      rw [if_neg h0, if_neg h1, if_neg h2]; exact pset_sub _ _

end T5
end UnanimousConsent

open UnanimousConsent

theorem solution (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    (hF : 0 < E.F (Ici (priorMean E.G))) :
    ∃ M : Mechanism, M.IsOptimal E ∧
      ∃ (t : ℝ) (I : Finset (ℝ × ℝ)), I.card ≤ 2 ∧ (∀ ab ∈ I, ab.1 < ab.2) ∧
        (∃ l ∈ E.Λ, M.τ l = detTest E.G (thresholdSet t)) ∧
        ∀ l ∈ E.Λ, ∃ Θ₁ : Set ℝ,
          (Θ₁ = thresholdSet t ∨ ∃ ab ∈ I, Θ₁ = intervalSet ab.1 ab.2) ∧
          M.τ l = detTest E.G Θ₁ ∧ M.P l ⊆ {condPost E.G Θ₁} :=
  T5.part_b E hE h5 hF
