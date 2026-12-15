-- Prove2me | solution 1 for BSSSampleRobust.Asymptotic.lemma_EC2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:46:56.271988+00:00
-- url     : https://prove2.me/submissions/cc1b362f-54ac-4d09-bf5d-148cf5831ce5

import Mathlib
import Definitions.hex_ff.hex_52.Def_BSSSampleRobust_Asymptotic_Sampling

open MeasureTheory Filter
open scoped ENNReal Topology

namespace BSSSampleRobust.Asymptotic.EC2Aux
open BSSSampleRobust.Asymptotic

lemma lint_completion {E : Type*} [MeasurableSpace E] (Q : Measure E) {F : E → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ x : NullMeasurableSpace E Q, F x ∂Q.completion = ∫⁻ x, F x ∂Q := by
  let i : NullMeasurableSpace E Q → E := fun x => x
  have hid : Measurable i := by
    intro s hs; exact hs.nullMeasurableSet
  have hmap : Q.completion.map i = Q := by
    ext s hs
    rw [Measure.map_apply hid hs]; exact Measure.completion_apply Q s
  conv_rhs => rw [← hmap]
  rw [lintegral_map hF hid]

lemma toENNReal_real (r : ℝ) : ((r : EReal)).toENNReal = ENNReal.ofReal r := by
  rcases le_or_gt r 0 with h | h
  · rw [ENNReal.ofReal_of_nonpos h]; exact EReal.toENNReal_of_nonpos (by exact_mod_cast h)
  · simp [EReal.toENNReal, ENNReal.ofReal]

lemma expect_integrable {E : Type*} [MeasurableSpace E] (Q : Measure E) {g : E → ℝ}
    (hg : Integrable g Q) (hgm : Measurable g) :
    expectation Q (fun z => (g z : EReal)) = ((∫ z, g z ∂Q : ℝ) : EReal) := by
  unfold expectation DupacovaWets.Consistency.expect
  simp only [toENNReal_real, ← EReal.coe_neg]
  erw [lint_completion Q (F := fun z => ENNReal.ofReal (g z)) (by fun_prop),
    lint_completion Q (F := fun z => ENNReal.ofReal (-g z)) (by fun_prop)]
  have h1 : ∫⁻ z, ENNReal.ofReal (g z) ∂Q ≠ ∞ := (hg.lintegral_lt_top).ne
  have h2 : ∫⁻ z, ENNReal.ofReal (-g z) ∂Q ≠ ∞ := (hg.neg.lintegral_lt_top).ne
  rw [if_neg h1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg]
  rw [← EReal.coe_ennreal_toReal h1, ← EReal.coe_ennreal_toReal h2]
  rfl


lemma ae_of_concentrated {E : Type*} [MeasurableSpace E] {Z : Set E} {Q : Measure E}
    (hQ : concentrated Z Q) : ∀ᵐ z ∂Q, z ∈ Z := by
  obtain ⟨hP, h1⟩ := hQ
  unfold expectation DupacovaWets.Consistency.expect at h1
  have hneg : ∀ z : NullMeasurableSpace E Q,
      (-(truncated Z (fun _ => (1:ℝ)) z)).toENNReal = 0 := by
    intro z; unfold truncated; split_ifs
    · exact EReal.toENNReal_of_nonpos (by norm_num)
    · simp
  have h0 : ∫⁻ ξ : NullMeasurableSpace E Q, (-truncated Z (fun _ => (1:ℝ)) ξ).toENNReal
      ∂Q.completion = 0 := by simp only [hneg, lintegral_zero]
  rw [h0, EReal.coe_ennreal_zero, sub_zero] at h1
  split_ifs at h1 with hI
  · exact absurd h1 (not_eq_of_beq_eq_false rfl)
  have hL : ∫⁻ z : NullMeasurableSpace E Q, (truncated Z (fun _ => (1:ℝ)) z).toENNReal
      ∂Q.completion = 1 := by exact_mod_cast h1
  obtain ⟨g, hgm, hgle, hgeq⟩ := exists_measurable_le_lintegral_eq (μ := Q.completion)
    (fun z : NullMeasurableSpace E Q => (truncated Z (fun _ => (1:ℝ)) z).toENNReal)
  have hg1 : ∀ z, g z ≤ 1 := by
    intro z; refine (hgle z).trans ?_
    show (truncated Z (fun _ => (1:ℝ)) z).toENNReal ≤ 1
    unfold truncated; split_ifs
    · rw [toENNReal_real]; simp
    · simp
  have hgZ : ∀ z, z ∉ Z → g z = 0 := by
    intro z hz; have h := hgle z
    change g z ≤ (truncated Z (fun _ => (1:ℝ)) z).toENNReal at h
    unfold truncated at h; rw [if_neg hz] at h; simpa using h
  have : IsProbabilityMeasure Q.completion := ⟨by
    rw [show (Set.univ : Set (NullMeasurableSpace E Q)) = (Set.univ : Set E) from rfl]
    exact (Measure.completion_apply Q _).trans measure_univ⟩
  have hint : ∫⁻ z, (1 - g z) ∂Q.completion = 0 := by
    rw [lintegral_sub hgm (by rw [← hgeq, hL]; simp) (Filter.Eventually.of_forall hg1)]
    simp [← hgeq, hL]
  rw [lintegral_eq_zero_iff (by fun_prop)] at hint
  have : ∀ᵐ z ∂Q.completion, z ∈ Z := by
    filter_upwards [hint] with z hz
    by_contra hzZ
    have h0 := hgZ z hzZ
    have hz' : 1 - g z = 0 := hz
    rw [h0] at hz'; simp at hz'
  exact this

lemma int_of_expect_le {E : Type*} [MeasurableSpace E] (Q : Measure E) {u : E → ℝ}
    (hu : Measurable u) (hu0 : ∀ z, 0 ≤ u z) {θ : ℝ}
    (h : expectation Q (fun z => (u z : EReal)) ≤ (θ : EReal)) :
    Integrable u Q ∧ ∫ z, u z ∂Q ≤ θ := by
  have hfin : ∫⁻ z, ENNReal.ofReal (u z) ∂Q ≠ ∞ := by
    intro hI
    unfold expectation DupacovaWets.Consistency.expect at h
    simp only [toENNReal_real] at h
    erw [lint_completion Q (F := fun z => ENNReal.ofReal (u z)) (by fun_prop)] at h
    rw [if_pos hI] at h
    exact absurd h (by simp)
  have hI : Integrable u Q := by
    refine ⟨hu.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ z, ‖u z‖ₑ = ENNReal.ofReal (u z) := by
      intro z; rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hu0 z)]
    simp_rw [this]; exact lt_top_iff_ne_top.2 hfin
  refine ⟨hI, ?_⟩
  rw [expect_integrable Q hI hu] at h
  exact_mod_cast h



abbrev V (p : ℝ≥0∞) (d : ℕ) := Vec p (Fin d)

lemma get_coupling {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ} {Q ν : Measure (V p d)} {θ : ℝ}
    (hW : WassersteinDRO.Duality.wassersteinDistance 1 Q ν ≤ ENNReal.ofReal θ) (hθ : 0 ≤ θ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ π : Measure (V p d × V p d), π.map Prod.fst = Q ∧ π.map Prod.snd = ν ∧
      ∫⁻ x, ENNReal.ofReal ‖x.1 - x.2‖ ∂π < ENNReal.ofReal (θ + δ) := by
  unfold WassersteinDRO.Duality.wassersteinDistance at hW
  rw [div_one, ENNReal.rpow_one] at hW
  have hlt : ENNReal.ofReal θ < ENNReal.ofReal (θ + δ) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  obtain ⟨π, hπ⟩ := iInf_lt_iff.1 (hW.trans_lt hlt)
  obtain ⟨hc, hπ'⟩ := iInf_lt_iff.1 hπ
  refine ⟨π, hc.1, hc.2, ?_⟩
  simpa [Real.rpow_one] using hπ'

lemma emp_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (data : Fin N → V p d) :
    ∀ᵐ y ∂(WassersteinDRO.Duality.empiricalDistribution data), y ∈ Set.range data := by
  unfold WassersteinDRO.Duality.empiricalDistribution
  rw [ae_iff]
  have hm : MeasurableSet {a | a ∉ Set.range data} :=
    (Set.finite_range data).measurableSet.compl
  rw [Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply]
  simp [Measure.dirac_apply' _ hm]

lemma integral_emp {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (data : Fin N → V p d)
    (g : V p d → ℝ) :
    ∫ y, g y ∂(WassersteinDRO.Duality.empiricalDistribution data) =
      (N : ℝ)⁻¹ * ∑ j, g (data j) := by
  unfold WassersteinDRO.Duality.empiricalDistribution
  rw [integral_smul_measure, integral_finset_sum_measure]
  · simp [integral_dirac, smul_eq_mul]
  · intro j _; exact (integrable_dirac (by simp))


lemma core {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (hN : 1 ≤ N) (data : Fin N → V p d)
    (Q : Measure (V p d)) [IsProbabilityMeasure Q]
    (f : V p d → ℝ) (hf : Measurable f) (Z' : Set (V p d)) (hZ' : ∀ᵐ x ∂Q, x ∈ Z')
    (B : ℝ) (hB : ∀ x ∈ Z', |f x| ≤ B) (σ : V p d → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hbd : ∀ x ∈ Z', ∀ j, f x ≤ σ (data j) + k * ‖x - data j‖)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ)
    (hW : WassersteinDRO.Duality.wassersteinDistance 1 Q
      (WassersteinDRO.Duality.empiricalDistribution data) ≤ ENNReal.ofReal θ) :
    Integrable f Q ∧ ∫ x, f x ∂Q ≤ (N : ℝ)⁻¹ * ∑ j, σ (data j) + k * (θ + δ) := by
  have hfi : Integrable f Q := by
    refine Integrable.of_bound hf.aestronglyMeasurable B ?_
    filter_upwards [hZ'] with z hz
    rw [Real.norm_eq_abs]; exact hB z hz
  refine ⟨hfi, ?_⟩
  obtain ⟨π, hc1, hc2, hcost⟩ := get_coupling hW hθ hδ
  set ν := WassersteinDRO.Duality.empiricalDistribution data with hν
  have hπfin : IsFiniteMeasure π := by
    constructor
    have : π Set.univ = (π.map Prod.fst) Set.univ := by
      rw [Measure.map_apply measurable_fst MeasurableSet.univ]; rfl
    rw [this, hc1]; simp
  set S := Finset.univ.image data with hS
  set σ' : V p d → ℝ := fun y => ∑ v ∈ S, Set.indicator {v} (fun _ => σ v) y with hσ'
  have hσ'm : Measurable σ' := by
    refine Finset.measurable_sum _ fun v _ => ?_
    exact (measurable_const.indicator (measurableSet_singleton v))
  have hσ'eq : ∀ j, σ' (data j) = σ (data j) := by
    intro j
    simp only [hσ', Set.indicator_apply, Set.mem_singleton_iff]
    rw [Finset.sum_ite_eq]
    simp [hS]
  have hZπ : ∀ᵐ x ∂π, x.1 ∈ Z' := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [hc1]; exact hZ'
  have hDπ : ∀ᵐ x ∂π, x.2 ∈ Set.range data := by
    refine ae_of_ae_map measurable_snd.aemeasurable ?_
    rw [hc2]; exact emp_ae data
  have hf1 : Integrable (fun x : V p d × V p d => f x.1) π := by
    have : Integrable f (π.map Prod.fst) := by rw [hc1]; exact hfi
    exact (integrable_map_measure hf.aestronglyMeasurable
      measurable_fst.aemeasurable).1 this
  have hνi : Integrable σ' ν := by
    rw [hν]; unfold WassersteinDRO.Duality.empiricalDistribution
    refine Integrable.smul_measure ?_ (by simp; omega)
    refine integrable_finset_sum_measure.2 fun j _ => ?_
    exact integrable_dirac (by simp)
  have hσ2 : Integrable (fun x : V p d × V p d => σ' x.2) π := by
    have : Integrable σ' (π.map Prod.snd) := by rw [hc2]; exact hνi
    exact (integrable_map_measure hσ'm.aestronglyMeasurable
      measurable_snd.aemeasurable).1 this
  have hnm : Measurable (fun x : V p d × V p d => ‖x.1 - x.2‖) := by fun_prop
  have hcfin : ∫⁻ x, ENNReal.ofReal ‖x.1 - x.2‖ ∂π ≠ ∞ := ne_top_of_lt (hcost.trans ENNReal.ofReal_lt_top)
  have hni : Integrable (fun x : V p d × V p d => ‖x.1 - x.2‖) π := by
    refine ⟨hnm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    have : ∀ x : V p d × V p d, ‖‖x.1 - x.2‖‖ₑ = ENNReal.ofReal ‖x.1 - x.2‖ := by
      intro x; rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg _)]
    simp_rw [this]; exact lt_top_iff_ne_top.2 hcfin
  have hnint : ∫ x, ‖x.1 - x.2‖ ∂π ≤ θ + δ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => norm_nonneg _)
      hnm.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) hcost.le
  have hQf : ∫ x, f x ∂Q = ∫ x, f x.1 ∂π := by
    rw [← hc1, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have hσint : ∫ x, σ' x.2 ∂π = (N : ℝ)⁻¹ * ∑ j, σ (data j) := by
    rw [← integral_map measurable_snd.aemeasurable hσ'm.aestronglyMeasurable, hc2, hν,
      integral_emp]
    simp_rw [hσ'eq]
  rw [hQf]
  calc ∫ x, f x.1 ∂π ≤ ∫ x, (σ' x.2 + k * ‖x.1 - x.2‖) ∂π := by
        refine integral_mono_ae hf1 (hσ2.add (hni.const_mul k)) ?_
        filter_upwards [hZπ, hDπ] with x hx1 hx2
        obtain ⟨j, hj⟩ := hx2
        show f x.1 ≤ σ' x.2 + k * ‖x.1 - x.2‖
        rw [← hj, hσ'eq]
        exact hbd x.1 hx1 j
    _ = ∫ x, σ' x.2 ∂π + k * ∫ x, ‖x.1 - x.2‖ ∂π := by
        rw [integral_add hσ2 (hni.const_mul k), integral_const_mul]
    _ ≤ (N : ℝ)⁻¹ * ∑ j, σ (data j) + k * (θ + δ) := by
        rw [hσint]; gcongr


lemma ae_range_of_W0 {p : ℝ≥0∞} [Fact (1 ≤ p)] {d N : ℕ} (hN : 1 ≤ N) (data : Fin N → V p d)
    (Q : Measure (V p d)) [IsProbabilityMeasure Q]
    (hW : WassersteinDRO.Duality.wassersteinDistance 1 Q
      (WassersteinDRO.Duality.empiricalDistribution data) ≤ ENNReal.ofReal 0) :
    ∀ᵐ x ∂Q, x ∈ Set.range data := by
  set D := Set.range data with hD
  have hDc : IsClosed D := (Set.finite_range data).isClosed
  have hDne : D.Nonempty := ⟨data ⟨0, by omega⟩, ⟨_, rfl⟩⟩
  set U : ℕ → Set (V p d) := fun n => {x | (1 / ((n : ℝ) + 1)) ≤ Metric.infDist x D} with hU
  have hUm : ∀ n, MeasurableSet (U n) := fun n =>
    measurableSet_le measurable_const (Metric.continuous_infDist_pt D).measurable
  have hU0 : ∀ n, Q (U n) = 0 := by
    intro n
    set c : ℝ := 1 / ((n : ℝ) + 1) with hc
    have hcpos : 0 < c := by positivity
    have key : ∀ δ : ℝ, 0 < δ → ENNReal.ofReal c * Q (U n) ≤ ENNReal.ofReal δ := by
      intro δ hδ
      obtain ⟨π, hc1, hc2, hcost⟩ := get_coupling hW le_rfl hδ
      rw [zero_add] at hcost
      have hDπ : ∀ᵐ x ∂π, x.2 ∈ D := by
        refine ae_of_ae_map measurable_snd.aemeasurable ?_
        rw [hc2]; exact emp_ae data
      have hT : MeasurableSet (Prod.fst ⁻¹' U n : Set (V p d × V p d)) := measurable_fst (hUm n)
      have hQU : Q (U n) = π (Prod.fst ⁻¹' U n) := by
        rw [← hc1, Measure.map_apply measurable_fst (hUm n)]
      rw [hQU, ← lintegral_indicator_const hT]
      refine le_trans ?_ hcost.le
      refine lintegral_mono_ae ?_
      filter_upwards [hDπ] with x hx
      by_cases hxT : x ∈ Prod.fst ⁻¹' U n
      · rw [Set.indicator_of_mem hxT]
        apply ENNReal.ofReal_le_ofReal
        have h1 : c ≤ Metric.infDist x.1 D := hxT
        have h2 := Metric.infDist_le_dist_of_mem (x := x.1) hx
        rw [dist_eq_norm] at h2
        linarith
      · rw [Set.indicator_of_notMem hxT]; exact zero_le
    have hle : ENNReal.ofReal c * Q (U n) ≤ 0 := by
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      rw [zero_add]
      have := key ε (by exact_mod_cast hε)
      simpa using this
    have := le_antisymm hle zero_le
    rcases mul_eq_zero.1 this with h | h
    · simp at h; linarith
    · exact h
  have hsub : {x | x ∉ D} ⊆ ⋃ n, U n := by
    intro x hx
    have hpos : 0 < Metric.infDist x D := (hDc.notMem_iff_infDist_pos hDne).1 hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, hn.le⟩
  rw [ae_iff]
  exact measure_mono_null hsub (measure_iUnion_null hU0)


lemma sum_ne_bot_s {N : ℕ} (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) (s : Finset (Fin N)) :
    ∑ j ∈ s, v j ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2 ⟨h a, ih⟩

lemma sum_ne_bot {N : ℕ} (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) : ∑ j, v j ≠ ⊥ :=
  sum_ne_bot_s v h _

lemma sum_top {N : ℕ} (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) (j0 : Fin N) (hj : v j0 = ⊤) :
    ∑ j, v j = ⊤ := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), hj]
  exact EReal.top_add_of_ne_bot (sum_ne_bot_s v h _)

lemma coe_sum_s {N : ℕ} (σ : Fin N → ℝ) (s : Finset (Fin N)) :
    ∑ j ∈ s, (σ j : EReal) = ((∑ j ∈ s, σ j : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

lemma average_coe {N : ℕ} (hN : 1 ≤ N) (σ : Fin N → ℝ) :
    average (fun j => (σ j : EReal)) = (((N : ℝ)⁻¹ * ∑ j, σ j : ℝ) : EReal) := by
  unfold average scale
  have hne : (N : ℝ)⁻¹ ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [if_neg hne, EReal.coe_mul]
  congr 1
  exact coe_sum_s σ _

lemma average_ne_bot {N : ℕ} (hN : 1 ≤ N) (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) :
    average v ≠ ⊥ := by
  unfold average scale
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [if_neg hpos.ne']
  have hs := sum_ne_bot v h
  intro hb
  rcases EReal.mul_eq_bot _ _ |>.1 hb with h1 | h1 | h1 | h1
  · exact EReal.coe_ne_bot _ h1.1
  · exact hs h1.2
  · exact EReal.coe_ne_top _ h1.1
  · exact absurd (EReal.coe_pos.2 hpos) (not_lt.2 h1.1.le)

lemma average_top {N : ℕ} (v : Fin N → EReal) (h : ∀ j, v j ≠ ⊥) (j0 : Fin N)
    (hj : v j0 = ⊤) : average v = ⊤ := by
  have hN : 1 ≤ N := by have := j0.2; omega
  unfold average scale
  have hpos : (0 : ℝ) < (N : ℝ)⁻¹ := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  rw [if_neg hpos.ne', sum_top v h j0 hj]
  exact EReal.mul_top_of_pos (by exact_mod_cast hpos)

lemma scale_nonneg {a : ℝ} (ha : 0 ≤ a) {v : EReal} (hv : 0 ≤ v) : 0 ≤ scale a v := by
  unfold scale
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by exact_mod_cast ha) hv


theorem EC2 (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (f : Vec p (Fin d) → ℝ) (hf : Measurable f)
    (Z : Set (Vec p (Fin d))) (N : ℕ) (hN : 1 ≤ N)
    (data : Fin N → Vec p (Fin d)) (hdata : ∀ j, data j ∈ Z)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 2 * θ₁ ≤ θ₂) :
    transportWorst Z (WassersteinDRO.Duality.empiricalDistribution data) θ₁
        (fun z => (f z : EReal)) ≤
      average (fun j => supremum {z | z ∈ Z ∧ ‖z - data j‖ ≤ θ₂} f) +
      scale (4 * θ₁ / θ₂) (absSup Z f) := by
  have hθ₂0 : 0 ≤ θ₂ := by linarith
  set sv : Fin N → EReal := fun j => supremum {z | z ∈ Z ∧ ‖z - data j‖ ≤ θ₂} f with hsv
  have hfs : ∀ j, ∀ z ∈ Z, ‖z - data j‖ ≤ θ₂ → (f z : EReal) ≤ sv j := by
    intro j z hz hzc
    exact le_biSup (fun z => (f z : EReal)) (show z ∈ {z | z ∈ Z ∧ ‖z - data j‖ ≤ θ₂} from ⟨hz, hzc⟩)
  have hcs : ∀ j, (f (data j) : EReal) ≤ sv j := fun j =>
    hfs j (data j) (hdata j) (by simp [hθ₂0])
  have hsbot : ∀ j, sv j ≠ ⊥ := fun j => ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hcs j)
  have hAc : ∀ z ∈ Z, ((|f z| : ℝ) : EReal) ≤ absSup Z f := by
    intro z hz
    unfold absSup supremum
    exact le_biSup (fun z => ((|f z| : ℝ) : EReal)) hz
  have hA0 : 0 ≤ absSup Z f :=
    le_trans (by exact_mod_cast abs_nonneg (f (data ⟨0, by omega⟩))) (hAc _ (hdata _))
  have hscale0 : 0 ≤ scale (4 * θ₁ / θ₂) (absSup Z f) := scale_nonneg (by positivity) hA0
  -- trivial case: some local supremum is infinite
  by_cases htop : ∃ j, sv j = ⊤
  · obtain ⟨j0, hj0⟩ := htop
    rw [average_top sv hsbot j0 hj0, EReal.top_add_of_ne_bot (ne_bot_of_le_ne_bot (by simp) hscale0)]
    exact le_top
  push_neg at htop
  set σ : Vec p (Fin d) → ℝ := fun y => (supremum {z | z ∈ Z ∧ ‖z - y‖ ≤ θ₂} f).toReal with hσ
  have hσeq : ∀ j, sv j = (σ (data j) : EReal) := fun j =>
    (EReal.coe_toReal (htop j) (hsbot j)).symm
  have hfσ : ∀ j, ∀ z ∈ Z, ‖z - data j‖ ≤ θ₂ → f z ≤ σ (data j) := by
    intro j z hz hzc
    have := hfs j z hz hzc; rw [hσeq j] at this; exact_mod_cast this
  have havg : average sv = (((N : ℝ)⁻¹ * ∑ j, σ (data j) : ℝ) : EReal) := by
    rw [← average_coe hN]; congr 1; funext j; exact hσeq j
  change transportWorst Z _ θ₁ _ ≤ average sv + _
  rw [havg]
  unfold transportWorst
  refine iSup_le fun Q => iSup_le fun hQ => iSup_le fun hW => ?_
  have hP : IsProbabilityMeasure Q := hQ.1
  have hZ := ae_of_concentrated hQ
  rcases eq_or_lt_of_le hθ₁ with h0 | hpos
  · -- θ₁ = 0
    subst h0
    have hD := ae_range_of_W0 hN data Q hW
    set M : ℝ := ∑ i, |σ (data i)| with hM
    have hMi : ∀ i, |σ (data i)| ≤ M := fun i =>
      Finset.single_le_sum (f := fun i => |σ (data i)|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    set k : ℝ := ∑ i, ∑ j, 2 * M / ‖data i - data j‖ with hk
    have hterm : ∀ i j, 0 ≤ 2 * M / ‖data i - data j‖ := fun i j => by
      have : 0 ≤ M := (abs_nonneg _).trans (hMi i)
      positivity
    have hk0 : 0 ≤ k := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hterm i j
    have hkij : ∀ i j, 2 * M / ‖data i - data j‖ ≤ k := by
      intro i j
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, 2 * M / ‖data i - data j‖)
        (fun i _ => Finset.sum_nonneg fun j _ => hterm i j) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j => 2 * M / ‖data i - data j‖)
        (fun j _ => hterm i j) (Finset.mem_univ j)
    set B : ℝ := ∑ i, |f (data i)| with hB
    have hZ' : ∀ᵐ x ∂Q, x ∈ Z ∩ Set.range data := by
      filter_upwards [hZ, hD] with x h1 h2 using ⟨h1, h2⟩
    have hBb : ∀ x ∈ Z ∩ Set.range data, |f x| ≤ B := by
      rintro x ⟨_, i, rfl⟩
      exact Finset.single_le_sum (f := fun i => |f (data i)|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
    have hbd : ∀ x ∈ Z ∩ Set.range data, ∀ j, f x ≤ σ (data j) + k * ‖x - data j‖ := by
      rintro x ⟨hxZ, i, rfl⟩ j
      by_cases hij : data i = data j
      · rw [hij, sub_self, norm_zero, mul_zero, add_zero]
        exact hfσ j (data j) (hdata j) (by simp [hθ₂0])
      · have h1 : f (data i) ≤ σ (data i) := hfσ i (data i) (hdata i) (by simp [hθ₂0])
        have h2 : σ (data i) ≤ M := (le_abs_self _).trans (hMi i)
        have h3 : -M ≤ σ (data j) := by have := hMi j; linarith [neg_abs_le (σ (data j))]
        have hnpos : 0 < ‖data i - data j‖ := norm_pos_iff.2 (sub_ne_zero.2 hij)
        have h4 : 2 * M ≤ k * ‖data i - data j‖ := by
          have := mul_le_mul_of_nonneg_right (hkij i j) hnpos.le
          rwa [div_mul_cancel₀ _ hnpos.ne'] at this
        linarith
    have hfi : Integrable f Q := (core hN data Q f hf _ hZ' B hBb σ k hk0 hbd le_rfl one_pos hW).1
    have hle : ∫ x, f x ∂Q ≤ (N : ℝ)⁻¹ * ∑ j, σ (data j) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := (core hN data Q f hf _ hZ' B hBb σ k hk0 hbd le_rfl
        (show 0 < ε / (k + 1) by positivity) hW).2
      have hkε : k * (0 + ε / (k + 1)) ≤ ε := by
        rw [zero_add, mul_div_assoc']
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    rw [expect_integrable Q hfi hf]
    calc (((∫ x, f x ∂Q : ℝ)) : EReal) ≤ (((N : ℝ)⁻¹ * ∑ j, σ (data j) : ℝ) : EReal) := by
          exact_mod_cast hle
      _ ≤ _ := le_add_of_nonneg_right hscale0
  · have hθ₂pos : 0 < θ₂ := by linarith
    have hfac : 0 < 4 * θ₁ / θ₂ := by positivity
    by_cases hA : absSup Z f = ⊤
    · simp only [scale, hfac.ne', if_false, hA]
      rw [EReal.mul_top_of_pos (by exact_mod_cast hfac), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    have hAbot : absSup Z f ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hA0
    set A := (absSup Z f).toReal with hAdef
    have hAeq : absSup Z f = (A : EReal) := (EReal.coe_toReal hA hAbot).symm
    have hfA : ∀ z ∈ Z, |f z| ≤ A := by
      intro z hz; have := hAc z hz; rw [hAeq] at this; exact_mod_cast this
    have hA0' : 0 ≤ A := (abs_nonneg _).trans (hfA _ (hdata ⟨0, by omega⟩))
    set k := 2 * A / θ₂ with hkdef
    have hk0 : 0 ≤ k := by positivity
    have hbd : ∀ x ∈ Z, ∀ j, f x ≤ σ (data j) + k * ‖x - data j‖ := by
      intro x hx j
      by_cases hxc : ‖x - data j‖ ≤ θ₂
      · have := hfσ j x hx hxc
        have : 0 ≤ k * ‖x - data j‖ := mul_nonneg hk0 (norm_nonneg _)
        linarith
      · push_neg at hxc
        have h1 : f x ≤ A := (le_abs_self _).trans (hfA x hx)
        have h2 : f (data j) ≤ σ (data j) := hfσ j (data j) (hdata j) (by simp [hθ₂0])
        have h3 : -A ≤ f (data j) := by have := hfA _ (hdata j); linarith [neg_abs_le (f (data j))]
        have h4 : 2 * A ≤ k * ‖x - data j‖ := by
          rw [hkdef, div_mul_eq_mul_div, le_div_iff₀ hθ₂pos]
          nlinarith
        linarith
    obtain ⟨hfi, hle⟩ := core hN data Q f hf Z hZ A hfA σ k hk0 hbd hθ₁ hpos hW
    rw [expect_integrable Q hfi hf]
    have hkθ : k * (θ₁ + θ₁) = 4 * θ₁ / θ₂ * A := by rw [hkdef]; field_simp; ring
    simp only [scale, hfac.ne', if_false]
    rw [hAeq, ← EReal.coe_mul, ← EReal.coe_add]
    exact_mod_cast (hle.trans (le_of_eq (by rw [hkθ])))

end BSSSampleRobust.Asymptotic.EC2Aux

open BSSSampleRobust.Asymptotic

theorem solution (p : ℝ≥0∞) [Fact (1 ≤ p)] (d : ℕ) (hd : 0 < d)
    (f : Vec p (Fin d) → ℝ) (hf : Measurable f)
    (Z : Set (Vec p (Fin d))) (N : ℕ) (hN : 1 ≤ N)
    (data : Fin N → Vec p (Fin d)) (hdata : ∀ j, data j ∈ Z)
    (θ₁ θ₂ : ℝ) (hθ₁ : 0 ≤ θ₁) (hθ₂ : 2 * θ₁ ≤ θ₂) :
    transportWorst Z (WassersteinDRO.Duality.empiricalDistribution data) θ₁
        (fun z => (f z : EReal)) ≤
      average (fun j => supremum {z | z ∈ Z ∧ ‖z - data j‖ ≤ θ₂} f) +
      scale (4 * θ₁ / θ₂) (absSup Z f) :=
  BSSSampleRobust.Asymptotic.EC2Aux.EC2 p d hd f hf Z N hN data hdata θ₁ θ₂ hθ₁ hθ₂
