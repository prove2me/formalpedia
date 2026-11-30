-- Prove2me | solution 1 for ScenarioApproach.Removal.violation_tail_le_removal_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T07:21:12.205799+00:00
-- url     : https://prove2.me/submissions/0586d5fc-1a7d-4b3d-9b64-d287272790dc

import Mathlib
import Definitions.hex_a0.hex_93.Def_ScenarioApproach_Generalization_violation
import Definitions.hex_b2.hex_f7.Def_ScenarioApproach_Removal_scenarioProgram
import Theorems.hex_85.hex_82.Thm_ScenarioExact_PartOne_choose_mul_integral_eq_binomial_sum
import Theorems.hex_c5.hex_37.Thm_ScenarioApproach_Removal_violation_tail_le_binomial_sum
import Theorems.hex_38.hex_31.Thm_ScenarioApproach_Removal_violation_event_subset_iUnion
import Theorems.hex_be.hex_b7.Thm_ScenarioApproach_Removal_removed_event_prob_eq_integral


-- ===== Dom =====

open MeasureTheory Set

namespace RemovalAux

/-- pointwise layer identity -/
lemma pow_eq_layer (k : ℕ) {ε α : ℝ} (hε : 0 ≤ ε) (hα : ε < α) :
    ENNReal.ofReal (α ^ k) = ENNReal.ofReal (ε ^ k) +
      ∫⁻ t in Ioi ε, (Ioi t).indicator (fun _ => ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) α := by
  have h1 : ∫⁻ t in Ioi ε, (Ioi t).indicator (fun _ => ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) α
      = ∫⁻ t in Ioc ε α, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    have : (Ioi ε).indicator (fun t => (Ioi t).indicator
        (fun _ => ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) α) =ᵐ[volume]
        (Ioc ε α).indicator (fun t => ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) := by
      have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ α := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t ht
      by_cases h1 : ε < t
      · by_cases h2 : t < α
        · simp [indicator, h1, h2, h2.le]
        · have : ¬ t ≤ α := fun h => h2 (lt_of_le_of_ne h ht)
          simp [indicator, h1, h2, this]
      · simp [indicator, h1]
    exact lintegral_congr_ae this
  rw [h1]
  have hint : IntervalIntegrable (fun t : ℝ => (k : ℝ) * t ^ (k - 1)) volume ε α := by
    apply Continuous.intervalIntegrable; fun_prop
  have hnn : ∀ t ∈ Ioc ε α, 0 ≤ (k : ℝ) * t ^ (k - 1) := fun t ht =>
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hε.trans ht.1.le) _)
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · rw [← intervalIntegral.integral_of_le hα.le]
    have hval : ∫ t in ε..α, (k : ℝ) * t ^ (k - 1) = α ^ k - ε ^ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [intervalIntegral.integral_const_mul, integral_pow]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        push_cast
        field_simp
    rw [hval, ← ENNReal.ofReal_add (pow_nonneg hε _)]
    · congr 1; ring
    · linarith [pow_le_pow_left₀ hε hα.le k]
  · exact (hint.1)
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hnn)

/-- Tonelli identity for the truncated moment. -/
lemma lintegral_pow_eq (μ : Measure ℝ) [SFinite μ] (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∫⁻ α in Ioi ε, ENNReal.ofReal (α ^ k) ∂μ = ENNReal.ofReal (ε ^ k) * μ (Ioi ε) +
      ∫⁻ t in Ioi ε, ENNReal.ofReal ((k : ℝ) * t ^ (k - 1)) * μ (Ioi t) := by
  have h1 : ∫⁻ α in Ioi ε, ENNReal.ofReal (α ^ k) ∂μ = ∫⁻ α in Ioi ε, (ENNReal.ofReal (ε ^ k) +
      ∫⁻ t in Ioi ε, (Ioi t).indicator (fun _ => ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) α) ∂μ :=
    setLIntegral_congr_fun measurableSet_Ioi (fun α hα => pow_eq_layer k hε hα)
  have hmeas : Measurable (Function.uncurry fun (α t : ℝ) =>
      (Ioi t).indicator (fun _ => ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) α) := by
    have : (Function.uncurry fun (α t : ℝ) =>
        (Ioi t).indicator (fun _ => ENNReal.ofReal ((k : ℝ) * t ^ (k - 1))) α) =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p => ENNReal.ofReal ((k : ℝ) * p.2 ^ (k - 1))) := by
      ext p; simp [indicator, Function.uncurry]
    rw [this]
    refine Measurable.indicator (by fun_prop) ?_
    exact measurableSet_lt measurable_snd measurable_fst
  rw [h1, lintegral_add_left measurable_const, setLIntegral_const, mul_comm]
  congr 1
  rw [lintegral_lintegral_swap (hmeas.aemeasurable)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  beta_reduce
  rw [lintegral_indicator_const measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi]
  congr 1
  congr 1
  ext x; simp only [mem_inter_iff, mem_Ioi]
  constructor
  · exact fun h => h.1
  · intro h; exact ⟨h, lt_trans (mem_Ioi.1 ht) h⟩

lemma dominate (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (k : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ t, ε ≤ t → μ (Ioi t) ≤ ν (Ioi t)) :
    ∫⁻ α in Ioi ε, ENNReal.ofReal (α ^ k) ∂μ ≤ ∫⁻ α in Ioi ε, ENNReal.ofReal (α ^ k) ∂ν := by
  rw [lintegral_pow_eq μ k hε, lintegral_pow_eq ν k hε]
  refine add_le_add (mul_le_mul_right (h ε le_rfl) _) ?_
  refine setLIntegral_mono' measurableSet_Ioi (fun t ht => ?_)
  exact mul_le_mul_right (h t (le_of_lt ht)) _

end RemovalAux


-- ===== Beta =====

open MeasureTheory Set

namespace RemovalAux

lemma lintegral_Ioc_ofReal {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (hnn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (∫ x in a..b, f x) := by
  rw [intervalIntegral.integral_of_le hab, ofReal_integral_eq_lintegral_ofReal]
  · exact (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (Filter.Eventually.of_forall fun x hx => hnn x (Ioc_subset_Icc_self hx))

/-- the Beta density (unnormalised form of `ScenarioExact.PartOne`) -/
noncomputable def betaDens (m d : ℕ) (α : ℝ) : ℝ :=
  (m.choose d : ℝ) * ((1 - α) ^ (m - d) * ((d : ℝ) * α ^ (d - 1)))

noncomputable def betaMeas (m d : ℕ) : Measure ℝ :=
  (volume.restrict (Iic (1 : ℝ))).withDensity (fun α => ENNReal.ofReal (betaDens m d α))

lemma betaDens_nonneg (m d : ℕ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 ≤ betaDens m d α := by
  unfold betaDens
  have : 0 ≤ 1 - α := by linarith
  positivity

lemma betaDens_cont (m d : ℕ) : Continuous (betaDens m d) := by
  unfold betaDens; fun_prop

instance (m d : ℕ) : SFinite (betaMeas m d) := by unfold betaMeas; infer_instance

lemma setLIntegral_betaMeas (m d : ℕ) (g : ℝ → ENNReal) (hg : Measurable g) {t : ℝ} :
    ∫⁻ α in Ioi t, g α ∂(betaMeas m d) =
      ∫⁻ α in Ioc t 1, ENNReal.ofReal (betaDens m d α) * g α := by
  unfold betaMeas
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ (by
      exact ENNReal.measurable_ofReal.comp (betaDens_cont m d).measurable) hg measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Iic]
  rfl

lemma betaMeas_Ioi {m d : ℕ} (hd : 1 ≤ d) (hm : d ≤ m) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    betaMeas m d (Ioi t) =
      ENNReal.ofReal (∑ i ∈ Finset.range d, (m.choose i : ℝ) * t ^ i * (1 - t) ^ (m - i)) := by
  have h := setLIntegral_betaMeas m d (fun _ => 1) measurable_const (t := t)
  rw [setLIntegral_one] at h
  rw [h]
  simp only [mul_one]
  rw [lintegral_Ioc_ofReal (betaDens_cont m d) ht1
    (fun x hx => betaDens_nonneg m d (ht0.trans hx.1) hx.2)]
  congr 1
  rw [← ScenarioExact.PartOne.choose_mul_integral_eq_binomial_sum hd hm t ht0 ht1]
  unfold betaDens
  rw [intervalIntegral.integral_const_mul]

lemma betaMeas_moment {N k d : ℕ} (hd : 1 ≤ d) (hkd : k + d ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) :
    ∫⁻ α in Ioi ε, ENNReal.ofReal (α ^ k) ∂(betaMeas (N - k) d) =
      ENNReal.ofReal (((N - k).choose d : ℝ) * d / ((k + d : ℕ) * (N.choose (k + d) : ℝ)) *
        ∑ i ∈ Finset.range (k + d), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)) := by
  rw [setLIntegral_betaMeas _ _ _ (by fun_prop)]
  have hpt : ∀ α ∈ Ioc ε 1, ENNReal.ofReal (betaDens (N - k) d α) * ENNReal.ofReal (α ^ k) =
      ENNReal.ofReal (betaDens (N - k) d α * α ^ k) := fun α hα =>
    (ENNReal.ofReal_mul (betaDens_nonneg _ _ (hε0.trans hα.1.le) hα.2)).symm
  rw [setLIntegral_congr_fun measurableSet_Ioc hpt,
    lintegral_Ioc_ofReal (by unfold betaDens; fun_prop) hε1 (fun x hx =>
      mul_nonneg (betaDens_nonneg _ _ (hε0.trans hx.1) hx.2) (pow_nonneg (hε0.trans hx.1) _))]
  congr 1
  have hkd1 : 1 ≤ k + d := by omega
  rw [← ScenarioExact.PartOne.choose_mul_integral_eq_binomial_sum hkd1 hkd ε hε0 hε1]
  have hC : (N.choose (k + d) : ℝ) ≠ 0 := by
    have := Nat.choose_pos hkd; positivity
  have hkd' : ((k + d : ℕ) : ℝ) ≠ 0 := by positivity
  have hfun : (fun α => betaDens (N - k) d α * α ^ k) = fun α =>
      (((N - k).choose d : ℝ) * d / ((k + d : ℕ) : ℝ)) *
        ((1 - α) ^ (N - (k + d)) * (((k + d : ℕ) : ℝ) * α ^ (k + d - 1))) := by
    funext α
    unfold betaDens
    have e1 : N - k - d = N - (k + d) := by omega
    have e2 : α ^ (d - 1) * α ^ k = α ^ (k + d - 1) := by
      rw [← pow_add]; congr 1; omega
    rw [e1]
    field_simp
    rw [← e2]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  field_simp

end RemovalAux


-- ===== Glue =====

open MeasureTheory Set

namespace RemovalAux
open ScenarioApproach.Removal

variable {d N : ℕ} {Δ : Type*} [MeasurableSpace Δ]

/-- the kept sample: restriction of `ω` to the indices outside `J`, reindexed by `Fin M`. -/
noncomputable def restr (J : Finset (Fin N)) (ω : Fin N → Δ) : Fin (Fintype.card {i // i ∉ J}) → Δ :=
  fun j => ω ((Fintype.equivFin {i // i ∉ J}).symm j)

lemma restr_eq (J : Finset (Fin N)) :
    (restr J : (Fin N → Δ) → _) =
      (MeasurableEquiv.piCongrLeft (fun _ => Δ) (Fintype.equivFin {i // i ∉ J})) ∘ Prod.fst ∘
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Δ) (fun i => i ∉ J)) := by
  funext ω j
  obtain ⟨i, rfl⟩ := (Fintype.equivFin {i // i ∉ J}).surjective j
  simp only [Function.comp, restr, Equiv.symm_apply_apply]
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

lemma restr_mp (P : Measure Δ) [IsProbabilityMeasure P] (J : Finset (Fin N)) :
    MeasurePreserving (restr J) (Measure.pi fun _ : Fin N => P)
      (Measure.pi fun _ : Fin (Fintype.card {i // i ∉ J}) => P) := by
  rw [restr_eq]
  have h1 := measurePreserving_piCongrLeft (fun _ : Fin (Fintype.card {i // i ∉ J}) => P)
    (Fintype.equivFin {i // i ∉ J})
  have h3 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => P) (fun i => i ∉ J)
  have h2 : MeasurePreserving (Prod.fst : ({i // i ∉ J} → Δ) × ({i // ¬ i ∉ J} → Δ) → _)
      ((Measure.pi fun _ : {i // i ∉ J} => P).prod (Measure.pi fun _ : {i // ¬ i ∉ J} => P))
      (Measure.pi fun _ : {i // i ∉ J} => P) := measurePreserving_fst
  exact h1.comp (h2.comp h3)

lemma feasibleSet_restr (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (Θδ : Δ → Set (EuclideanSpace ℝ (Fin d))) (J : Finset (Fin N)) (ω : Fin N → Δ) :
    feasibleSet Θ Θδ (restr J ω) = feasibleSetWithout Θ Θδ ω J := by
  ext θ
  simp only [feasibleSet, feasibleSetWithout, restr, mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have := h2 (Fintype.equivFin {i // i ∉ J} ⟨i, hi⟩)
    simpa using this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun j => h2 _ ((Fintype.equivFin {i // i ∉ J}).symm j).2⟩

lemma isSolution_restr_iff (Θ : Set (EuclideanSpace ℝ (Fin d)))
    (Θδ : Δ → Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (J : Finset (Fin N)) (ω : Fin N → Δ) (θ : EuclideanSpace ℝ (Fin d)) :
    IsSolution Θ Θδ c (restr J ω) θ ↔ IsSolutionWithout Θ Θδ c ω J θ := by
  unfold IsSolution IsSolutionWithout
  rw [feasibleSet_restr]

lemma measurable_violation (P : Measure Δ) [IsProbabilityMeasure P]
    (Θδ : Δ → Set (EuclideanSpace ℝ (Fin d)))
    (hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Δ | p.1 ∈ Θδ p.2}) :
    Measurable (ScenarioApproach.Generalization.violation P Θδ) := by
  unfold ScenarioApproach.Generalization.violation ScenarioApproach.Generalization.violationSet
  exact ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hmeas.compl)

lemma violation_le_one (P : Measure Δ) [IsProbabilityMeasure P]
    (Θδ : Δ → Set (EuclideanSpace ℝ (Fin d))) (θ : EuclideanSpace ℝ (Fin d)) :
    ScenarioApproach.Generalization.violation P Θδ θ ≤ 1 := by
  unfold ScenarioApproach.Generalization.violation
  have := ENNReal.toReal_mono ENNReal.one_ne_top
    (prob_le_one (μ := P) (s := ScenarioApproach.Generalization.violationSet Θδ θ))
  simpa using this

end RemovalAux


-- ===== Main =====

open MeasureTheory Set

namespace RemovalAux
open ScenarioApproach.Removal

variable {d N k : ℕ} {Δ : Type*} [MeasurableSpace Δ]

lemma card_compl_subtype (J : Finset (Fin N)) (hJ : J.card = k) :
    Fintype.card {i // i ∉ J} = N - k := by
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hJ]

lemma tail_le (P : Measure Δ) [IsProbabilityMeasure P]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (Θδ : Δ → Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d))
    (hconv : ConvexClosedConstraints Θ Θδ)
    (hexu : ExistsUniqueSolution Θ Θδ c)
    (hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Δ | p.1 ∈ Θδ p.2})
    (hsol_meas : ∀ (m : ℕ) (θs : (Fin m → Δ) → EuclideanSpace ℝ (Fin d)),
      (∀ ω, IsSolution Θ Θδ c ω (θs ω)) → Measurable θs)
    (hd : 1 ≤ d) (hkd : k + d ≤ N)
    (J : Finset (Fin N)) (hJ : J.card = k)
    (θJ : (Fin N → Δ) → EuclideanSpace ℝ (Fin d))
    (hθJ : ∀ ω, IsSolutionWithout Θ Θδ c ω J (θJ ω))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Measure.pi (fun _ : Fin N => P)
        {ω | t < ScenarioApproach.Generalization.violation P Θδ (θJ ω)} ≤
      ENNReal.ofReal (∑ i ∈ Finset.range d,
        ((N - k).choose i : ℝ) * t ^ i * (1 - t) ^ (N - k - i)) := by
  have hM := card_compl_subtype J hJ
  set M := Fintype.card {i // i ∉ J} with hMdef
  let θs : (Fin M → Δ) → EuclideanSpace ℝ (Fin d) := fun ω' => (hexu M ω').exists.choose
  have hθs : ∀ ω', IsSolution Θ Θδ c ω' (θs ω') := fun ω' => (hexu M ω').exists.choose_spec
  have hθs_meas : Measurable θs := hsol_meas M θs hθs
  have heq : ∀ ω, θJ ω = θs (restr J ω) := fun ω =>
    (hexu M (restr J ω)).unique ((isSolution_restr_iff Θ Θδ c J ω _).2 (hθJ ω)) (hθs _)
  have hS : MeasurableSet {ω' : Fin M → Δ | t < ScenarioApproach.Generalization.violation P Θδ (θs ω')} :=
    measurableSet_lt measurable_const ((measurable_violation P Θδ hmeas).comp hθs_meas)
  have hset : {ω | t < ScenarioApproach.Generalization.violation P Θδ (θJ ω)} =
      restr J ⁻¹' {ω' : Fin M → Δ | t < ScenarioApproach.Generalization.violation P Θδ (θs ω')} := by
    ext ω
    change (t < _) ↔ (t < _)
    rw [heq ω]
  rw [hset, (restr_mp P J).measure_preimage hS.nullMeasurableSet]
  have := ScenarioApproach.Removal.violation_tail_le_binomial_sum P Θ Θδ c hconv hexu hmeas hd
    (by omega) θs hθs hθs_meas t ht0 ht1
  have hB : (∑ i ∈ Finset.range d, (M.choose i : ℝ) * t ^ i * (1 - t) ^ (M - i)) =
      ∑ i ∈ Finset.range d, ((N - k).choose i : ℝ) * t ^ i * (1 - t) ^ (N - k - i) := by
    rw [hM]
  rw [← hB]
  exact this

end RemovalAux


-- ===== T1 =====
lemma chooseId (N k d : ℕ) (hd : 1 ≤ d) (hkd : k + d ≤ N) :
    N.choose k * (N - k).choose d * d = (k + d - 1).choose k * (k + d) * N.choose (k + d) := by
  have h1 := Nat.choose_mul (n := N) (k := k + d) (s := k) (by omega)
  rw [show k + d - k = d by omega] at h1
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have h2 := Nat.add_one_mul_choose_eq (k + d') d'
  rw [show k + (d' + 1) - 1 = k + d' by omega]
  have e1 : (k + d').choose d' = (k + d').choose k := by
    rw [Nat.choose_symm_add]
  have e2 : (k + d' + 1).choose (d' + 1) = (k + (d' + 1)).choose k := by
    rw [show k + d' + 1 = k + (d' + 1) by omega, Nat.choose_symm_add]
  rw [e1, e2] at h2
  rw [← h1]
  calc N.choose (k + (d' + 1)) * (k + (d' + 1)).choose k * (d' + 1)
      = N.choose (k + (d' + 1)) * ((k + (d' + 1)).choose k * (d' + 1)) := by ring
    _ = N.choose (k + (d' + 1)) * ((k + d' + 1) * (k + d').choose k) := by rw [h2]
    _ = _ := by ring


-- ===== MainThm =====

open MeasureTheory Set
open ScenarioApproach.Removal RemovalAux

theorem solution {d N k : ℕ} {Δ : Type*} [MeasurableSpace Δ]
    (P : Measure Δ) [IsProbabilityMeasure P]
    (Θ : Set (EuclideanSpace ℝ (Fin d))) (Θδ : Δ → Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d))
    (hconv : ConvexClosedConstraints Θ Θδ)
    (hexu : ExistsUniqueSolution Θ Θδ c)
    (hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × Δ | p.1 ∈ Θδ p.2})
    (hsol_meas : ∀ (m : ℕ) (θs : (Fin m → Δ) → EuclideanSpace ℝ (Fin d)),
      (∀ ω, IsSolution Θ Θδ c ω (θs ω)) → Measurable θs)
    (hd : 1 ≤ d) (hN : d ≤ N) (hkN : k ≤ N)
    (I : (Fin N → Δ) → Finset (Fin N)) (hIcard : ∀ ω, (I ω).card = k)
    (θk : (Fin N → Δ) → EuclideanSpace ℝ (Fin d))
    (hθk : ∀ ω, IsSolutionWithout Θ Θδ c ω (I ω) (θk ω))
    (hviol : ∀ᵐ ω ∂(Measure.pi (fun _ : Fin N => P)), ∀ i ∈ I ω, θk ω ∉ Θδ (ω i))
    (hθk_meas : Measurable θk)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Measure.pi (fun _ : Fin N => P) {ω | ε < ScenarioApproach.Generalization.violation P Θδ (θk ω)} ≤
      ENNReal.ofReal (((k + d - 1).choose k : ℝ) *
        ∑ i ∈ Finset.range (k + d), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i)) := by
  set T := ∑ i ∈ Finset.range (k + d), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) with hTdef
  by_cases hkd : k + d ≤ N
  swap
  · -- the right-hand side is at least one
    have hT : 1 ≤ T := by
      have h := add_pow ε (1 - ε) N
      rw [show ε + (1 - ε) = 1 by ring, one_pow] at h
      have h1e : 0 ≤ 1 - ε := by linarith
      calc (1 : ℝ) = _ := h
        _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ε ^ i * (1 - ε) ^ (N - i) :=
          Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ T := by
          rw [hTdef]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (by omega)) ?_
          intro i _ _
          positivity
    have hC : (1 : ℝ) ≤ ((k + d - 1).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    calc _ ≤ (1 : ENNReal) := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le hC hT)
  -- main case
  let θI : Finset (Fin N) → (Fin N → Δ) → EuclideanSpace ℝ (Fin d) := fun J ω =>
    (fun ω' => (hexu _ ω').exists.choose) (restr J ω)
  have hθI : ∀ J ω, IsSolutionWithout Θ Θδ c ω J (θI J ω) := fun J ω =>
    (isSolution_restr_iff Θ Θδ c J ω _).1 (hexu _ (restr J ω)).exists.choose_spec
  have hθI_meas : ∀ J, Measurable (θI J) := fun J =>
    (hsol_meas _ (fun ω' => (hexu _ ω').exists.choose)
      (fun ω' => (hexu _ ω').exists.choose_spec)).comp (restr_mp P J).measurable
  have h511 := violation_event_subset_iUnion P Θ Θδ c hexu I hIcard θk hθk hviol θI hθI ε
  set X : ℝ := ((N - k).choose d : ℝ) * d / ((k + d : ℕ) * (N.choose (k + d) : ℝ)) * T with hX
  have perJ : ∀ J ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
      Measure.pi (fun _ : Fin N => P) {ω | (∀ i ∈ J, θI J ω ∉ Θδ (ω i)) ∧
        ε < ScenarioApproach.Generalization.violation P Θδ (θI J ω)} ≤ ENNReal.ofReal X := by
    intro J hJ
    have hJcard : J.card = k := (Finset.mem_powersetCard.1 hJ).2
    rw [removed_event_prob_eq_integral P Θ Θδ c hexu hmeas J hJcard (θI J) (hθI J) (hθI_meas J)
      ε hε0 hε1]
    have hVm : Measurable fun ω => ScenarioApproach.Generalization.violation P Θδ (θI J ω) :=
      (measurable_violation P Θδ hmeas).comp (hθI_meas J)
    calc _ ≤ ∫⁻ α in Ioi ε, ENNReal.ofReal (α ^ k) ∂(Measure.map (fun ω =>
            ScenarioApproach.Generalization.violation P Θδ (θI J ω))
            (Measure.pi (fun _ : Fin N => P))) := lintegral_mono_set Ioc_subset_Ioi_self
      _ ≤ ∫⁻ α in Ioi ε, ENNReal.ofReal (α ^ k) ∂(betaMeas (N - k) d) := by
          refine dominate _ _ k hε0 (fun t ht => ?_)
          rw [Measure.map_apply hVm measurableSet_Ioi]
          by_cases ht1 : t ≤ 1
          · rw [betaMeas_Ioi hd (by omega) (hε0.trans ht) ht1]
            exact tail_le P Θ Θδ c hconv hexu hmeas hsol_meas hd hkd J hJcard (θI J) (hθI J) t
              (hε0.trans ht) ht1
          · have : (fun ω => ScenarioApproach.Generalization.violation P Θδ (θI J ω)) ⁻¹' Ioi t
                = ∅ := by
              ext ω
              simp only [mem_preimage, mem_Ioi, mem_empty_iff_false, iff_false, not_lt]
              exact (violation_le_one P Θδ _).trans (le_of_lt (not_le.1 ht1))
            rw [this, measure_empty]; exact bot_le
      _ = ENNReal.ofReal X := betaMeas_moment hd hkd hε0 hε1
  calc _ ≤ Measure.pi (fun _ : Fin N => P) (⋃ J ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          {ω : Fin N → Δ | (∀ i ∈ J, θI J ω ∉ Θδ (ω i)) ∧
            ε < ScenarioApproach.Generalization.violation P Θδ (θI J ω)}) :=
        measure_mono_ae h511
    _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          Measure.pi (fun _ : Fin N => P) {ω : Fin N → Δ | (∀ i ∈ J, θI J ω ∉ Θδ (ω i)) ∧
            ε < ScenarioApproach.Generalization.violation P Θδ (θI J ω)} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard k, ENNReal.ofReal X :=
        Finset.sum_le_sum perJ
    _ = ENNReal.ofReal (((k + d - 1).choose k : ℝ) * T) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        have hid := chooseId N k d hd hkd
        have hidR : (N.choose k : ℝ) * ((N - k).choose d : ℝ) * d =
            ((k + d - 1).choose k : ℝ) * ((k + d : ℕ) : ℝ) * (N.choose (k + d) : ℝ) := by
          exact_mod_cast hid
        have hC : (N.choose (k + d) : ℝ) ≠ 0 := by
          have := Nat.choose_pos hkd; positivity
        have hkd' : ((k + d : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hX]
        field_simp
        linear_combination T * hidR
