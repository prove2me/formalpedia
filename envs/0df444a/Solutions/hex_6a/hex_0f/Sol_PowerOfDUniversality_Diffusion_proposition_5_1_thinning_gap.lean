-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_thinning_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:24:06.389081+00:00
-- url     : https://prove2.me/submissions/327d61cf-297b-41ca-90a4-17a4a1160462

import Mathlib

open MeasureTheory Filter Topology ProbabilityTheory Complex
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.ThinD

/-- Characteristic function of the exponential law. -/
lemma charFun_exp (ρ θ : ℝ) (hρ : 0 < ρ) :
    charFun (expMeasure ρ) θ = (ρ : ℂ) / ((ρ : ℂ) - θ * I) := by
  rw [charFun_apply_real]
  unfold expMeasure gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (f := gammaPDF 1 ρ)
    (measurable_gammaPDFReal 1 ρ).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hpt : ∀ x : ℝ, (gammaPDF 1 ρ x).toReal • Complex.exp (θ * x * I) =
      Set.indicator (Set.Ioi 0) (fun x : ℝ => (ρ : ℂ) * Complex.exp ((θ * I - ρ) * x)) x +
      Set.indicator {0} (fun _ => (ρ : ℂ)) x := by
    intro x
    have hg : (gammaPDF 1 ρ x).toReal = if 0 ≤ x then ρ * Real.exp (-(ρ * x)) else 0 := by
      have := exponentialPDF_eq ρ x
      unfold exponentialPDF at this
      unfold gammaPDF
      rw [show gammaPDFReal 1 ρ x = exponentialPDFReal ρ x from rfl]
      rw [this, ENNReal.toReal_ofReal]
      split_ifs <;> positivity
    rw [hg]
    rcases lt_trichotomy x 0 with hx | hx | hx
    · rw [if_neg (not_le.mpr hx), Set.indicator_of_notMem (by simp; linarith),
        Set.indicator_of_notMem (by simp; linarith)]
      simp
    · subst hx; simp
    · rw [if_pos hx.le, Set.indicator_of_mem (by simpa using hx),
        Set.indicator_of_notMem (by simp; linarith)]
      simp only [add_zero, Complex.real_smul]
      push_cast
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      ring
  simp_rw [hpt]
  have hint : Integrable (Set.indicator (Set.Ioi 0)
      (fun x : ℝ => (ρ : ℂ) * Complex.exp ((θ * I - ρ) * x))) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi (by simp [hρ]) 0).const_mul _
  have hint0 : Integrable (Set.indicator ({0} : Set ℝ) (fun _ => (ρ : ℂ))) := by
    rw [integrable_indicator_iff (measurableSet_singleton 0)]
    exact integrableOn_const (by simp) (by simp)
  rw [integral_add hint hint0, integral_indicator measurableSet_Ioi,
    integral_indicator (measurableSet_singleton 0)]
  simp only [Measure.restrict_singleton, Real.volume_singleton, zero_smul, integral_zero_measure,
    add_zero]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simp [hρ]) 0]
  have hne : (θ : ℂ) * I - ρ ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this; linarith
  have hne2 : (ρ : ℂ) - θ * I ≠ 0 := by
    intro h; apply hne; linear_combination -h
  field_simp
  simp
  ring


lemma norm_charFun_exp_le (ρ θ : ℝ) (hρ : 0 < ρ) :
    ‖(ρ : ℂ) / ((ρ : ℂ) - θ * I)‖ ≤ 1 := by
  rw [norm_div]
  have hn : ‖(ρ : ℂ) - θ * I‖ = Real.sqrt (ρ ^ 2 + θ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1; simp; ring
  have hp : ‖(ρ : ℂ)‖ = ρ := by simp [abs_of_pos hρ]
  rw [hn, hp, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  calc ρ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq hρ.le).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)

/-- Integral of `exp(iθ Σ_{r∈s} e_r)` under i.i.d. exponential coordinates. -/
lemma integral_exp_sum (ρ θ : ℝ) (hρ : 0 < ρ) (s : Finset ℕ) :
    ∫ e, Complex.exp (θ * ((∑ r ∈ s, e r : ℝ) : ℂ) * I)
        ∂(Measure.infinitePi fun _ : ℕ => expMeasure ρ) =
      ((ρ : ℂ) / ((ρ : ℂ) - θ * I)) ^ s.card := by
  have := isProbabilityMeasure_expMeasure hρ
  have hpt : ∀ e : ℕ → ℝ, Complex.exp (θ * ((∑ r ∈ s, e r : ℝ) : ℂ) * I) =
      ∏ i : s, Complex.exp (θ * ((s.restrict e i : ℝ) : ℂ) * I) := by
    intro e
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_coe_sort s]
    rfl
  simp_rw [hpt]
  change ∫ e, (fun y : (i : s) → ℝ => ∏ i : s, Complex.exp (θ * ((y i : ℝ) : ℂ) * I))
    (s.restrict e) ∂(Measure.infinitePi fun _ : ℕ => expMeasure ρ) = _
  rw [integral_restrict_infinitePi (fun _ : ℕ => expMeasure ρ) (s := s)
    (f := fun y : (i : s) → ℝ => ∏ i : s, Complex.exp (θ * ((y i : ℝ) : ℂ) * I))]
  · rw [integral_fintype_prod_eq_prod (f := fun (_ : s) (x : ℝ) => Complex.exp (θ * (x : ℂ) * I))]
    simp_rw [← charFun_apply_real, charFun_exp ρ θ hρ]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  · exact (Continuous.aestronglyMeasurable (by fun_prop))

/-- Index of the first kept event. -/
noncomputable def tau {α : Type*} (K : Set α) (m : ℕ → α) : ℕ := sInf {r | 1 ≤ r ∧ m r ∈ K}

lemma tau_eq_iff {α : Type*} (K : Set α) (m : ℕ → α) (l : ℕ) (hl : 1 ≤ l) :
    tau K m = l ↔ m l ∈ K ∧ ∀ r, 1 ≤ r → r < l → m r ∉ K := by
  unfold tau
  constructor
  · intro h
    have hne : ({r | 1 ≤ r ∧ m r ∈ K} : Set ℕ).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      rw [hc, Nat.sInf_empty] at h; omega
    have hm := Nat.sInf_mem hne
    rw [h] at hm
    refine ⟨hm.2, fun r hr1 hrl hrK => ?_⟩
    have := Nat.sInf_le (show r ∈ {r | 1 ≤ r ∧ m r ∈ K} from ⟨hr1, hrK⟩)
    omega
  · rintro ⟨hK, hlt⟩
    apply le_antisymm
    · exact Nat.sInf_le (show l ∈ {r | 1 ≤ r ∧ m r ∈ K} from ⟨hl, hK⟩)
    · apply le_csInf ⟨l, show l ∈ {r | 1 ≤ r ∧ m r ∈ K} from ⟨hl, hK⟩⟩
      rintro r ⟨hr1, hrK⟩
      by_contra hc
      exact hlt r hr1 (by omega) hrK

lemma tau_eq_zero_iff {α : Type*} (K : Set α) (m : ℕ → α) :
    tau K m = 0 ↔ ∀ r, 1 ≤ r → m r ∉ K := by
  unfold tau
  constructor
  · intro h r hr hK
    have hne : ({r | 1 ≤ r ∧ m r ∈ K} : Set ℕ).Nonempty :=
      ⟨r, show r ∈ {r | 1 ≤ r ∧ m r ∈ K} from ⟨hr, hK⟩⟩
    have hm := Nat.sInf_mem hne
    rw [h] at hm
    exact absurd hm.1 (by omega)
  · intro h
    have : ({r | 1 ≤ r ∧ m r ∈ K} : Set ℕ) = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact h r
    rw [this, Nat.sInf_empty]

lemma tau_preimage {α : Type*} (K : Set α) (l : ℕ) (hl : 1 ≤ l) :
    tau K ⁻¹' {l} = Set.pi (Finset.Icc 1 l : Set ℕ) (fun r => if r = l then K else Kᶜ) := by
  ext m
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_Icc, Set.mem_Icc]
  rw [tau_eq_iff K m l hl]
  constructor
  · rintro ⟨hK, hlt⟩ r ⟨hr1, hrl⟩
    split_ifs with h
    · subst h; exact hK
    · exact hlt r hr1 (by omega)
  · intro h
    refine ⟨by simpa using h l ⟨hl, le_rfl⟩, fun r hr1 hrl => ?_⟩
    have := h r ⟨hr1, hrl.le⟩
    rw [if_neg (by omega)] at this
    exact this

lemma measurable_tau {α : Type*} [MeasurableSpace α] (K : Set α) (hK : MeasurableSet K) :
    Measurable (tau K) := by
  refine measurable_to_countable' fun l => ?_
  rcases Nat.eq_zero_or_pos l with h0 | hl
  · subst h0
    have : tau K ⁻¹' {0} = ⋂ r : ℕ, {m : ℕ → α | 1 ≤ r → m r ∉ K} := by
      ext m
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      exact tau_eq_zero_iff K m
    rw [this]
    refine MeasurableSet.iInter fun r => ?_
    by_cases hr : 1 ≤ r
    · simp only [hr, true_implies]
      exact hK.compl.preimage (measurable_pi_apply r)
    · simp [hr]
  · rw [tau_preimage K l hl]
    refine MeasurableSet.pi (Finset.countable_toSet _) fun r _ => ?_
    split_ifs
    · exact hK
    · exact hK.compl


lemma prob_tau {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Set α) (hK : MeasurableSet K) (l : ℕ) (hl : 1 ≤ l) :
    (Measure.infinitePi fun _ : ℕ => μ) (tau K ⁻¹' {l}) = μ K * μ Kᶜ ^ (l - 1) := by
  classical
  rw [tau_preimage K l hl, Measure.infinitePi_pi]
  · have e : ∀ r, μ (if r = l then K else Kᶜ) = if r = l then μ K else μ Kᶜ := by
      intro r; split_ifs <;> rfl
    simp_rw [e]
    rw [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne', if_pos (by simp; omega),
      Finset.prod_singleton, Finset.prod_const, Finset.card_erase_of_mem (by simp; omega),
      Nat.card_Icc]
    congr 2
  · intro r _
    split_ifs
    · exact hK
    · exact hK.compl

lemma prob_tau_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Set α) (hK : MeasurableSet K) (hp : 0 < μ K) :
    (Measure.infinitePi fun _ : ℕ => μ) (tau K ⁻¹' {0}) = 0 := by
  have hlt : μ Kᶜ < 1 := by
    rw [prob_compl_eq_one_sub hK]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have hsub : ∀ L : ℕ, tau K ⁻¹' {0} ⊆ Set.pi (Finset.Icc 1 L : Set ℕ) (fun _ => Kᶜ) := by
    intro L m hm
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hm
    rw [tau_eq_zero_iff] at hm
    intro r hr
    simp only [Finset.coe_Icc, Set.mem_Icc] at hr
    exact hm r hr.1
  have hle : ∀ L : ℕ, (Measure.infinitePi fun _ : ℕ => μ) (tau K ⁻¹' {0}) ≤ μ Kᶜ ^ L := by
    intro L
    refine (measure_mono (hsub L)).trans_eq ?_
    rw [Measure.infinitePi_pi _ (fun _ _ => hK.compl), Finset.prod_const, Nat.card_Icc]
    simp
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  exact le_antisymm (ge_of_tendsto' ht hle) bot_le

lemma norm_exp_I (a b : ℝ) : ‖Complex.exp ((a : ℂ) * (b : ℂ) * I)‖ = 1 := by
  rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _

/-- **Thinning of an exponential clock.** -/
theorem first_gap {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (K : Set α) (hK : MeasurableSet K) (ρ : ℝ) (hρ : 0 < ρ) (hp : 0 < μ K) :
    ((Measure.infinitePi fun _ : ℕ => expMeasure ρ).prod
        (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun z => ∑ r ∈ Finset.Icc 1 (sInf {r : ℕ | 1 ≤ r ∧ z.2 r ∈ K}), z.1 r) =
      expMeasure ((μ K).toReal * ρ) := by
  have := isProbabilityMeasure_expMeasure hρ
  set p := (μ K).toReal with hpdef
  have hp0 : 0 < p := ENNReal.toReal_pos hp.ne' (measure_ne_top μ K)
  have hp1 : p ≤ 1 := by
    rw [hpdef]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have := isProbabilityMeasure_expMeasure (mul_pos hp0 hρ)
  set Pe := Measure.infinitePi fun _ : ℕ => expMeasure ρ
  set Pm := Measure.infinitePi fun _ : ℕ => μ
  set S : (ℕ → ℝ) × (ℕ → α) → ℝ :=
    fun z => ∑ r ∈ Finset.Icc 1 (sInf {r : ℕ | 1 ≤ r ∧ z.2 r ∈ K}), z.1 r with hSdef
  have hS : Measurable S := by
    have hG : Measurable (fun q : ℕ × ((ℕ → ℝ) × (ℕ → α)) =>
        ∑ r ∈ Finset.Icc 1 q.1, q.2.1 r) := by
      refine measurable_from_prod_countable_right
        (f := fun q : ℕ × ((ℕ → ℝ) × (ℕ → α)) => ∑ r ∈ Finset.Icc 1 q.1, q.2.1 r) fun l => ?_
      show Measurable fun y : (ℕ → ℝ) × (ℕ → α) => ∑ r ∈ Finset.Icc 1 l, y.1 r
      exact Finset.measurable_sum _ fun r _ => (measurable_pi_apply r).comp measurable_fst
    exact hG.comp (((measurable_tau K hK).comp measurable_snd).prodMk measurable_id)
  have := Measure.isProbabilityMeasure_map (μ := Pe.prod Pm) hS.aemeasurable
  apply Measure.ext_of_charFun
  funext θ
  set φ : ℂ := (ρ : ℂ) / ((ρ : ℂ) - θ * I)
  rw [charFun_exp _ θ (mul_pos hp0 hρ), charFun_apply_real,
    integral_map hS.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have hint : Integrable (fun z => Complex.exp (θ * (S z : ℂ) * I)) (Pe.prod Pm) := by
    refine Integrable.of_bound (Continuous.comp_aestronglyMeasurable
      (g := fun x : ℝ => Complex.exp (θ * (x : ℂ) * I)) (by fun_prop) hS.aemeasurable.aestronglyMeasurable)
      1 (ae_of_all _ fun z => (norm_exp_I θ (S z)).le)
  rw [integral_prod_symm _ hint]
  -- inner integral
  have hin : ∀ m : ℕ → α, ∫ e, Complex.exp (θ * (S (e, m) : ℂ) * I) ∂Pe = φ ^ tau K m := by
    intro m
    have := integral_exp_sum ρ θ hρ (Finset.Icc 1 (tau K m))
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    exact this
  simp_rw [hin]
  -- outer integral over the index of the first kept event
  have hφ : ‖φ‖ ≤ 1 := norm_charFun_exp_le ρ θ hρ
  rw [← integral_map (measurable_tau K hK).aemeasurable
    (measurable_of_countable (fun l : ℕ => φ ^ l)).aestronglyMeasurable]
  have := Measure.isProbabilityMeasure_map (μ := Pm) (measurable_tau K hK).aemeasurable
  rw [integral_countable]
  swap
  · refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun l => ?_)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hφ
  have hmass : ∀ l, (Pm.map (tau K)).real {l} = if l = 0 then 0 else p * (1 - p) ^ (l - 1) := by
    intro l
    rw [measureReal_def, Measure.map_apply (measurable_tau K hK) (measurableSet_singleton l)]
    split_ifs with h0
    · subst h0; rw [prob_tau_zero μ K hK hp]; simp
    · rw [prob_tau μ K hK l (by omega), ENNReal.toReal_mul, ENNReal.toReal_pow,
        prob_compl_eq_one_sub hK, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top]
      simp [hpdef]
  simp_rw [hmass]
  -- geometric series
  set ξ : ℂ := ((1 - p : ℝ) : ℂ) * φ
  have hξ : ‖ξ‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc (1 - p) * ‖φ‖ ≤ (1 - p) * 1 := mul_le_mul_of_nonneg_left hφ (by linarith)
      _ < 1 := by linarith
  have hgeo := (hasSum_geometric_of_norm_lt_one hξ).mul_left ((p : ℂ) * φ)
  have hsum : HasSum (fun l : ℕ => (if l = 0 then (0 : ℝ) else p * (1 - p) ^ (l - 1)) • φ ^ l)
      ((p : ℂ) * φ * (1 - ξ)⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, if_pos rfl, zero_smul, sub_zero]
    have hfun : (fun n : ℕ => (if n + 1 = 0 then (0 : ℝ) else p * (1 - p) ^ (n + 1 - 1)) •
        φ ^ (n + 1)) = (fun i => (p : ℂ) * φ * ξ ^ i) := by
      funext n
      rw [if_neg (by omega), Nat.add_sub_cancel, Complex.real_smul, pow_succ]
      simp only [ξ, mul_pow]
      push_cast
      ring
    rw [hfun]; simpa using hgeo
  rw [hsum.tsum_eq]
  have hD : (ρ : ℂ) - θ * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hD2 : ((p * ρ : ℝ) : ℂ) - θ * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
    rcases this with h | h <;> linarith
  have h1ξ : (1 : ℂ) - ξ ≠ 0 := by
    intro h
    have : ξ = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hξ; linarith
  have h1 : (1 : ℂ) - ξ = ((p : ℂ) * ρ - θ * I) / ((ρ : ℂ) - θ * I) := by
    simp only [ξ, φ]; push_cast; field_simp; ring
  push_cast at hD2 ⊢
  rw [h1, inv_div]
  simp only [φ]
  field_simp


end PowerOfDUniversality.Diffusion.ThinD

theorem solution {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (K : Set α) (hK : MeasurableSet K) (ρ : ℝ) (hρ : 0 < ρ)
    (hp : 0 < μ K) :
    ((Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure ρ).prod
        (Measure.infinitePi fun _ : ℕ => μ)).map
      (fun z => ∑ r ∈ Finset.Icc 1 (sInf {r : ℕ | 1 ≤ r ∧ z.2 r ∈ K}), z.1 r) =
      ProbabilityTheory.expMeasure ((μ K).toReal * ρ) :=
  PowerOfDUniversality.Diffusion.ThinD.first_gap μ K hK ρ hρ hp
