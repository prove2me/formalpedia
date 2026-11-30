-- Prove2me | solution 1 for Avram2004.EX.S_exists_filtration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:05:02.120043+00:00
-- url     : https://prove2.me/submissions/d8efd062-72ff-49aa-8e76-c22682676c1d

import Definitions.hex_4a.hex_cf.Def_Avram2004_EX_Defs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace Avram2004.EX.FILT

noncomputable def grid (r : ℝ≥0) (n j : ℕ) : ℝ≥0 := ((j : ℝ≥0) / 2 ^ n) * r

noncomputable def tseq (r t : ℝ≥0) (n i : ℕ) : ℝ≥0 := if i ≤ 2 ^ n then grid r n i else r + t

lemma grid_le (r : ℝ≥0) (n j : ℕ) (hj : j ≤ 2 ^ n) : grid r n j ≤ r := by
  unfold grid
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  have : (j : ℝ≥0) / 2 ^ n ≤ 1 := by
    rw [div_le_one h2]; exact_mod_cast hj
  calc (j : ℝ≥0) / 2 ^ n * r ≤ 1 * r := by gcongr
    _ = r := one_mul r

lemma grid_mono (r : ℝ≥0) (n : ℕ) : Monotone (grid r n) := by
  intro i j hij
  unfold grid
  gcongr

lemma grid_top (r : ℝ≥0) (n : ℕ) : grid r n (2 ^ n) = r := by
  unfold grid
  have h2 : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
  push_cast
  rw [div_self h2, one_mul]

lemma grid_zero (r : ℝ≥0) (n : ℕ) : grid r n 0 = 0 := by simp [grid]

lemma grid_succ (r : ℝ≥0) (n j : ℕ) : grid r (n + 1) (2 * j) = grid r n j := by
  unfold grid
  have h2 : (2 : ℝ≥0) ^ n ≠ 0 := by positivity
  push_cast
  rw [pow_succ]
  congr 1
  field_simp

lemma tseq_mono (r t : ℝ≥0) (n : ℕ) : Monotone (tseq r t n) := by
  intro i j hij
  unfold tseq
  by_cases hi : i ≤ 2 ^ n
  · by_cases hj : j ≤ 2 ^ n
    · rw [if_pos hi, if_pos hj]; exact grid_mono r n hij
    · rw [if_pos hi, if_neg hj]
      exact (grid_le r n i hi).trans le_self_add
  · have hj : ¬ j ≤ 2 ^ n := fun h => hi (hij.trans h)
    rw [if_neg hi, if_neg hj]

noncomputable def gridAlg {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ j ∈ Finset.range (2 ^ n + 1), MeasurableSpace.comap (X (grid r n j)) (inferInstance : MeasurableSpace ℝ)

lemma gridAlg_mono {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) : Monotone (gridAlg X r) := by
  refine monotone_nat_of_le_succ fun n => ?_
  refine iSup₂_le fun j hj => ?_
  rw [← grid_succ r n j]
  have hj' : 2 * j ∈ Finset.range (2 ^ (n + 1) + 1) := by
    have := Finset.mem_range.1 hj
    rw [Finset.mem_range, pow_succ]; omega
  exact le_iSup₂ (f := fun j (_ : j ∈ Finset.range (2 ^ (n + 1) + 1)) =>
    MeasurableSpace.comap (X (grid r (n + 1) j)) (inferInstance : MeasurableSpace ℝ)) (2 * j) hj'

lemma gridAlg_le {Ω : Type*} {m : MeasurableSpace Ω} (X : ℝ≥0 → Ω → ℝ)
    (hXm : ∀ t, Measurable (X t)) (r : ℝ≥0) (n : ℕ) : gridAlg X r n ≤ m :=
  iSup₂_le fun j _ => (hXm _).comap_le

lemma indep_gridAlg {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (r t : ℝ≥0) (n : ℕ) :
    Indep (gridAlg X r n)
      (MeasurableSpace.comap (fun ω => X (r + t) ω - X r ω) (inferInstance : MeasurableSpace ℝ)) P := by
  have hXm := hX.measurable
  let ξ : ℕ → Ω → ℝ := fun i ω => X (tseq r t n (i + 1)) ω - X (tseq r t n i) ω
  have hind : iIndepFun ξ P := hX.indep_increments.nat (tseq_mono r t n)
  have hξm : ∀ i, Measurable (ξ i) := fun i => (hXm _).sub (hXm _)
  have hdis : Disjoint (Finset.range (2 ^ n)) {2 ^ n} := by simp
  have hI := hind.indepFun_finset (Finset.range (2 ^ n)) {2 ^ n} hdis hξm

  have hleft : gridAlg X r n ≤ MeasurableSpace.comap
      (fun a (i : Finset.range (2 ^ n)) => ξ i a) MeasurableSpace.pi := by
    refine iSup₂_le fun j hj => ?_
    have hj' : j ≤ 2 ^ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [← measurable_iff_comap_le]
    have hsum : X (grid r n j) = fun ω => ∑ i ∈ Finset.range j, ξ i ω := by
      funext ω
      have := Finset.sum_range_sub (fun i => X (tseq r t n i) ω) j
      simp only [ξ] at this ⊢
      rw [this]
      have h0 : tseq r t n 0 = 0 := by simp [tseq, grid_zero]
      have hjj : tseq r t n j = grid r n j := by simp [tseq, hj']
      rw [h0, hjj, hX.start_zero, sub_zero]
    rw [hsum]
    refine Finset.measurable_sum _ fun i hi => ?_
    have hi' : i ∈ Finset.range (2 ^ n) := by
      rw [Finset.mem_range] at hi ⊢; omega
    have : ξ i = (fun v : (Finset.range (2 ^ n)) → ℝ => v ⟨i, hi'⟩) ∘
        (fun a (i : Finset.range (2 ^ n)) => ξ i a) := rfl
    rw [this]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  have hright : MeasurableSpace.comap (fun ω => X (r + t) ω - X r ω)
      (inferInstance : MeasurableSpace ℝ) ≤ MeasurableSpace.comap
      (fun a (i : ({2 ^ n} : Finset ℕ)) => ξ i a) MeasurableSpace.pi := by
    rw [← measurable_iff_comap_le]
    have hlast : (fun ω => X (r + t) ω - X r ω) = ξ (2 ^ n) := by
      funext ω
      simp only [ξ, tseq, grid_top, le_refl, if_true, show ¬ (2 ^ n + 1 ≤ 2 ^ n) by omega,
        if_false]
    have : ξ (2 ^ n) = (fun v : ({2 ^ n} : Finset ℕ) → ℝ => v ⟨2 ^ n, by simp⟩) ∘
        (fun a (i : ({2 ^ n} : Finset ℕ)) => ξ i a) := rfl
    rw [hlast, this]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hI hleft) hright

lemma measurable_X_gridSup {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (r u : ℝ≥0) (hu : u ≤ r) :
    Measurable[⨆ n, gridAlg X r n] (X u) := by
  have hgrid : ∀ n j, j ≤ 2 ^ n → Measurable[⨆ n, gridAlg X r n] (X (grid r n j)) := by
    intro n j hj
    rw [measurable_iff_comap_le]
    refine le_trans ?_ (le_iSup (gridAlg X r) n)
    exact le_iSup₂ (f := fun j (_ : j ∈ Finset.range (2 ^ n + 1)) =>
      MeasurableSpace.comap (X (grid r n j)) (inferInstance : MeasurableSpace ℝ)) j
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  rcases eq_or_lt_of_le hu with rfl | hlt
  · have := hgrid 0 1 (by simp)
    rwa [show grid u 0 1 = u by simp [grid]] at this
  · have hr : 0 < r := lt_of_le_of_lt bot_le hlt
    let jn : ℕ → ℕ := fun n => ⌈(u / r) * 2 ^ n⌉₊
    have hjn : ∀ n, jn n ≤ 2 ^ n := by
      intro n
      refine Nat.ceil_le.2 ?_
      have : u / r ≤ 1 := (div_le_one hr).2 hu
      push_cast
      calc u / r * 2 ^ n ≤ 1 * 2 ^ n := by gcongr
        _ = 2 ^ n := one_mul _
    have hlow : ∀ n, u ≤ grid r n (jn n) := by
      intro n
      have h1 : (u / r) * 2 ^ n ≤ (jn n : ℝ≥0) := Nat.le_ceil _
      have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
      unfold grid
      rw [div_mul_eq_mul_div, le_div_iff₀ h2]
      calc u * 2 ^ n = (u / r * 2 ^ n) * r := by field_simp
        _ ≤ (jn n : ℝ≥0) * r := by gcongr
    have hup : ∀ n, grid r n (jn n) ≤ u + r * (1 / 2) ^ n := by
      intro n
      have h1 : (jn n : ℝ≥0) < (u / r) * 2 ^ n + 1 := Nat.ceil_lt_add_one bot_le
      have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
      unfold grid
      rw [div_mul_eq_mul_div, div_le_iff₀ h2]
      have e1 : (u + r * (1 / 2) ^ n) * 2 ^ n = u * 2 ^ n + r := by
        rw [add_mul, mul_assoc, ← mul_pow, one_div, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
      have e2 : (u / r * 2 ^ n + 1) * r = u * 2 ^ n + r := by
        rw [add_mul, one_mul, mul_comm (u / r), mul_assoc, div_mul_cancel₀ u hr.ne', mul_comm]
      have : (u + r * (1 / 2) ^ n) * 2 ^ n = (u / r * 2 ^ n + 1) * r := by rw [e1, e2]
      rw [this]
      exact mul_le_mul_of_nonneg_right h1.le bot_le
    have htend : Tendsto (fun n => grid r n (jn n)) atTop (𝓝[Ici u] u) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hlow n⟩
      have hz : Tendsto (fun n : ℕ => u + r * (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (u + r * 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)))
      rw [mul_zero, add_zero] at hz
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz hlow hup
    refine @measurable_of_tendsto_metrizable Ω ℝ (⨆ n, gridAlg X r n) _ _ _ _
      (fun n => X (grid r n (jn n))) (X u) (fun n => hgrid n (jn n) (hjn n)) ?_
    rw [tendsto_pi_nhds]
    intro ω
    exact (hX.right_continuous ω u).tendsto.comp htend

lemma indep_natural {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : Shared.IsSNLevy P X) (r t : ℝ≥0) :
    Indep (MeasurableSpace.comap (fun ω => X (r + t) ω - X r ω) (inferInstance : MeasurableSpace ℝ))
      (Filtration.natural X (fun t => (hX.measurable t).stronglyMeasurable) r) P := by
  have hXm := hX.measurable
  have h := indep_iSup_of_directed_le (fun n => indep_gridAlg P X hX r t n)
    (fun n => gridAlg_le X hXm r n) (((hXm _).sub (hXm _)).comap_le)
    (gridAlg_mono X r).directed_le
  refine (indep_of_indep_of_le_left h ?_).symm
  show (⨆ j ≤ r, MeasurableSpace.comap (X j) (inferInstance : MeasurableSpace ℝ)) ≤ _
  refine iSup₂_le fun u hu => ?_
  rw [← measurable_iff_comap_le]
  exact measurable_X_gridSup P X hX r u hu

lemma indep_of_tendsto {Ω : Type*} {𝓐 m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (h𝓐 : 𝓐 ≤ m) {Z : ℕ → Ω → ℝ} {Zl : Ω → ℝ}
    (hZm : ∀ n, Measurable (Z n)) (hZl : Measurable Zl)
    (hlim : ∀ ω, Tendsto (fun n => Z n ω) atTop (𝓝 (Zl ω)))
    (hind : ∀ n, Indep (MeasurableSpace.comap (Z n) (inferInstance : MeasurableSpace ℝ)) 𝓐 P) :
    Indep (MeasurableSpace.comap Zl (inferInstance : MeasurableSpace ℝ)) 𝓐 P := by
  rw [Indep_iff]
  rintro t1 A ⟨B, hB, rfl⟩ hA
  have hAm : MeasurableSet A := h𝓐 _ hA
  have key : ∀ (W : Ω → ℝ), Measurable W →
      Indep (MeasurableSpace.comap W (inferInstance : MeasurableSpace ℝ)) 𝓐 P →
      (P.restrict A).map W = P A • P.map W := by
    intro W hW hI
    ext C hC
    rw [Measure.map_apply hW hC, Measure.restrict_apply (hW hC), Measure.smul_apply,
      Measure.map_apply hW hC, smul_eq_mul, (Indep_iff _ _ _).1 hI _ _ ⟨C, hC, rfl⟩ hA, mul_comm]
  haveI : IsFiniteMeasure (P A • P.map Zl) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  have hfin : (P.restrict A).map Zl = P A • P.map Zl := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    have hn : ∀ n, ∫ x in A, f (Z n x) ∂P = (P A).toReal * ∫ x, f (Z n x) ∂P := by
      intro n
      have h : ∫ x, f x ∂((P.restrict A).map (Z n)) = ∫ x, f x ∂(P A • P.map (Z n)) := by
        rw [key (Z n) (hZm n) (hind n)]
      rw [integral_map (hZm n).aemeasurable f.continuous.aestronglyMeasurable,
        integral_smul_measure,
        integral_map (hZm n).aemeasurable f.continuous.aestronglyMeasurable] at h
      simpa [smul_eq_mul] using h
    have t1 : Tendsto (fun n => ∫ x in A, f (Z n x) ∂P) atTop (𝓝 (∫ x in A, f (Zl x) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      · intro n; exact (f.continuous.measurable.comp (hZm n)).aestronglyMeasurable
      · exact integrable_const _
      · intro n; exact Eventually.of_forall (fun x => f.norm_coe_le_norm _)
      · exact Eventually.of_forall (fun x => (f.continuous.tendsto _).comp (hlim x))
    have t2 : Tendsto (fun n => ∫ x, f (Z n x) ∂P) atTop (𝓝 (∫ x, f (Zl x) ∂P)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      · intro n; exact (f.continuous.measurable.comp (hZm n)).aestronglyMeasurable
      · exact integrable_const _
      · intro n; exact Eventually.of_forall (fun x => f.norm_coe_le_norm _)
      · exact Eventually.of_forall (fun x => (f.continuous.tendsto _).comp (hlim x))
    have heq := tendsto_nhds_unique (t1.congr hn) (t2.const_mul (P A).toReal)
    rw [integral_map hZl.aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
      integral_map hZl.aemeasurable f.continuous.aestronglyMeasurable]
    simpa [smul_eq_mul] using heq
  have h : ((P.restrict A).map Zl) B = (P A • P.map Zl) B := by rw [hfin]
  rw [Measure.map_apply hZl hB, Measure.restrict_apply (hZl hB), Measure.smul_apply,
    Measure.map_apply hZl hB, smul_eq_mul] at h
  rw [h, mul_comm]

theorem S_exists_filtration_pf {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Exit.IsSNLevy P X) :
    ∃ 𝓕 : Filtration ℝ≥0 m, Shared.IsSNLevyWrt 𝓕 P X := by
  have hX' : Shared.IsSNLevy P X := ⟨hX.measurable, hX.start_zero, hX.indep_increments,
    hX.stationary_increments, hX.right_continuous, hX.left_limits, hX.no_positive_jumps,
    hX.not_ae_monotone, hX.not_ae_antitone⟩
  have hsm : ∀ t, StronglyMeasurable (X t) := fun t => (hX'.measurable t).stronglyMeasurable
  refine ⟨(Filtration.natural X hsm).rightCont, ⟨hX', ?_, ?_, inferInstance⟩⟩
  · intro t
    exact ((Filtration.stronglyAdapted_natural hsm) t).measurable.mono
      (Filtration.le_rightCont _ t) le_rfl
  · intro s t
    rcases eq_zero_or_pos t with ht | ht
    · subst ht
      have h0 : (fun ω => X (s + 0) ω - X s ω) = fun _ => (0 : ℝ) := by funext ω; simp
      rw [h0, MeasurableSpace.comap_const]
      exact indep_bot_left _
    · set δ : ℕ → ℝ≥0 := fun n => t * (1 / 2) ^ (n + 1) with hδ
      have hδle : ∀ n, δ n ≤ t := fun n =>
        mul_le_of_le_one_right bot_le (pow_le_one₀ bot_le (by norm_num))
      have hδpos : ∀ n, 0 < δ n := fun n => mul_pos ht (pow_pos (by norm_num) _)
      have hδlim : Tendsto δ atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0) ^ (n + 1)) atTop (𝓝 0) :=
          (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp
            (tendsto_add_atTop_nat 1)
        show Tendsto (fun n => t * (1 / 2 : ℝ≥0) ^ (n + 1)) atTop (𝓝 0)
        simpa using h1.const_mul t
      have hsδ : Tendsto (fun n => s + δ n) atTop (𝓝[Ici s] s) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using (tendsto_const_nhds (x := s)).add hδlim, ?_⟩
        exact Eventually.of_forall (fun n => by simp)
      refine indep_of_tendsto P ((Filtration.natural X hsm).rightCont.le s)
        (Z := fun n ω => X (s + t) ω - X (s + δ n) ω)
        (fun n => (hX'.measurable _).sub (hX'.measurable _))
        ((hX'.measurable _).sub (hX'.measurable _)) ?_ ?_
      · intro ω
        exact tendsto_const_nhds.sub ((hX'.right_continuous ω s).tendsto.comp hsδ)
      · intro n
        have h1 := indep_natural P X hX' (s + δ n) (t - δ n)
        have e : s + δ n + (t - δ n) = s + t := by
          rw [add_assoc, add_tsub_cancel_of_le (hδle n)]
        rw [e] at h1
        refine indep_of_indep_of_le_right h1 ?_
        rw [Filtration.rightCont_eq]
        exact iInf₂_le (s + δ n) (lt_add_of_pos_right s (hδpos n))


end Avram2004.EX.FILT

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
open Avram2004 Avram2004.EX Avram2004.Markov92562e40

theorem solution {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℝ≥0 → Ω → ℝ) (hX : Exit.IsSNLevy P X) :
    ∃ 𝓕 : Filtration ℝ≥0 m, Shared.IsSNLevyWrt 𝓕 P X :=
  @Avram2004.EX.FILT.S_exists_filtration_pf Ω m P _ X hX
