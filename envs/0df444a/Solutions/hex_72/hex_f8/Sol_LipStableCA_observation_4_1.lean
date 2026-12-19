-- Prove2me | solution 1 for LipStableCA.observation_4_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:07.84019+00:00
-- url     : https://prove2.me/submissions/a676d32e-0e23-4436-b99f-0d32cfe44365

import Definitions.hex_32.hex_42.Def_LipStableCA_randomDiscount
open MeasureTheory

open LipStableCA

open MeasureTheory

local instance unit_prob : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw,Real.volume_Icc]

local instance discount_prob (n m : ℕ) : IsProbabilityMeasure (discountMeasure n m) := by
  unfold discountMeasure; infer_instance

local instance dseed_prob (n m : ℕ) : IsProbabilityMeasure (discountSeedMeasure n m) := by
  unfold discountSeedMeasure; infer_instance

private theorem coord_law {n m : ℕ} (i : Fin n) (B : Finset (Fin m)) :
    MeasurePreserving (fun U => U i B) (discountMeasure n m) unitLaw :=
  (measurePreserving_eval (fun _ => unitLaw) B).comp
    (measurePreserving_eval (fun _ => Measure.pi (fun _ : Finset (Fin m) => unitLaw)) i)

private theorem unit_ae : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private theorem disc_support (n m : ℕ) : ∀ᵐ U ∂discountMeasure n m, ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1 := by
  apply ae_all_iff.mpr; intro j
  apply ae_all_iff.mpr; intro B
  exact (coord_law j B).quasiMeasurePreserving.ae unit_ae

private theorem disc_bound {n m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (U : Fin n → Finset (Fin m) → ℝ)
    (hU : ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) (B : Finset (Fin m)) :
    discount ϵ U j B ∈ Set.Icc (1-ϵ) 1 := by
  unfold discount
  split
  · exact ⟨by linarith,le_rfl⟩
  have hu := hU j B
  have h := Real.rpow_le_one hu.1 hu.2 (by positivity : 0 ≤ 1 / (m : ℝ))
  have hn := Real.rpow_nonneg hu.1 (1 / (m : ℝ))
  exact ⟨by nlinarith,by nlinarith⟩

private theorem uniform_lt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitLaw.real (Set.Iio x) = x := by
  have he : Set.Iio x ∩ Set.Icc (0:ℝ) 1 = Set.Ico 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.le.trans hx.2⟩
  rw [measureReal_def,unitLaw,Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ico,
    sub_zero,ENNReal.toReal_ofReal hx.1]

private noncomputable def ra (m : ℕ) (ϵ x : ℝ) := 1 - ϵ * x ^ (1 / (m : ℝ))

private theorem ra_meas (m : ℕ) (ϵ : ℝ) : Measurable (ra m ϵ) := by unfold ra; fun_prop

private theorem ra_mem {m : ℕ} {ϵ x : ℝ} (h0 : 0 < ϵ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ra m ϵ x ∈ Set.Icc (1 - ϵ) 1 := by
  unfold ra
  have h := Real.rpow_le_one hx.1 hx.2 (by positivity : 0 ≤ 1 / (m : ℝ))
  have hn := Real.rpow_nonneg hx.1 (1 / (m : ℝ))
  exact ⟨by nlinarith, by nlinarith⟩

private theorem root_pow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (m : ℝ))) ^ m = x := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,div_mul_cancel₀ _ hp.ne',Real.rpow_one]

private theorem real_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : Set Ω} (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)

private theorem real_coord {n m : ℕ} (ϵ : ℝ) (i : Fin n) {B : Finset (Fin m)} (hB : B ≠ ∅)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (discountMeasure n m).real ((fun U => discount ϵ U i B) ⁻¹' s) = unitLaw.real ((ra m ϵ) ⁻¹' s) := by
  rw [measureReal_def,measureReal_def,← (coord_law i B).map_eq,
    Measure.map_apply (coord_law i B).measurable ((ra_meas _ _) hs)]
  simp only [discount,if_neg hB,Set.preimage_preimage,Function.comp_def,ra]

private theorem ra_tail {m : ℕ} (hm : 1 ≤ m) {ϵ b : ℝ} (h0 : 0 < ϵ) (hb : b ∈ Set.Icc (1-ϵ) 1) :
    unitLaw.real {x | b < ra m ϵ x} = ((1-b)/ϵ)^m := by
  let r := (1-b)/ϵ
  have hr : 0 ≤ r := div_nonneg (by linarith [hb.2]) h0.le
  have hu : r ≤ 1 := (div_le_one h0).mpr (by linarith [hb.1])
  have he : {x | b < ra m ϵ x} =ᵐ[unitLaw] Set.Iio (r ^ m) := by
    filter_upwards [unit_ae] with x hx
    apply propext
    change b < ra m ϵ x ↔ x < r ^ m
    have hn := Real.rpow_nonneg hx.1 (1/(m : ℝ))
    have ho : b < ra m ϵ x ↔ x ^ (1/(m : ℝ)) < r := by
      unfold ra r; rw [lt_div_iff₀ h0]; constructor <;> intro h <;> linarith
    rw [ho]
    constructor
    · intro h
      exact (root_pow hm hx.1) ▸ pow_lt_pow_left₀ h hn (by omega : m ≠ 0)
    · intro h
      by_contra! hn'
      have hp := pow_le_pow_left₀ hr hn' m
      rw [root_pow hm hx.1] at hp
      exact (not_le.mpr h) hp
  rw [measureReal_congr he]
  exact uniform_lt ⟨pow_nonneg hr _,pow_le_one₀ hr hu⟩

private theorem dens_integral {m : ℕ} (hm : 1 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) (c : ℝ) (hc : c ≤ 1) :
    (∫⁻ a in Set.Ioc c (1:ℝ), ENNReal.ofReal ((m:ℝ)*(1-a)^(m-1)/ϵ^m)) =
      ENNReal.ofReal (((1-c)/ϵ)^m) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hi : IntegrableOn (fun a => (m:ℝ)*(1-a)^(m-1)/ϵ^m) (Set.Ioc c (1:ℝ)) volume :=
    (show Continuous (fun a : ℝ => (m:ℝ)*(1-a)^(m-1)/ϵ^m) by fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume.restrict (Set.Ioc c 1)] (fun a => (m:ℝ)*(1-a)^(m-1)/ϵ^m) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := c) (b := (1:ℝ)))] with a ha
    have h := sub_nonneg.mpr ha.2
    change 0 ≤ (m:ℝ)*(1-a)^(m-1)/ϵ^m
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,←intervalIntegral.integral_of_le hc,
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^(m-1)) 1, integral_pow]
  rw [Nat.sub_add_cancel hm,sub_self,zero_pow (by omega : m ≠ 0),sub_zero,Nat.cast_sub hm,Nat.cast_one,sub_add_cancel]
  rw [mul_div_cancel₀ _ hp.ne',div_pow]

private theorem density_map {m : ℕ} (hm : 1 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) :
    unitLaw.map (ra m ϵ) = volume.withDensity (fun a => ENNReal.ofReal
      (if a ∈ Set.Icc (1-ϵ) 1 then (m:ℝ) * (1-a)^(m-1) / ϵ^m else 0)) := by
  let μ := unitLaw.map (ra m ϵ)
  let ν := volume.withDensity (fun a => ENNReal.ofReal
      (if a ∈ Set.Icc (1-ϵ) 1 then (m:ℝ) * (1-a)^(m-1) / ϵ^m else 0))
  have ht : ∀ b : ℝ, μ (Set.Ioi b) = ν (Set.Ioi b) := by
    intro b
    have he : ν (Set.Ioi b) = ∫⁻ a in Set.Ioc (max (1-ϵ) b) (1:ℝ), ENNReal.ofReal ((m:ℝ)*(1-a)^(m-1)/ϵ^m) := by
      have hi : (fun a => ENNReal.ofReal (if a ∈ Set.Icc (1-ϵ) 1 then (m:ℝ)*(1-a)^(m-1)/ϵ^m else 0)) =
          (Set.Icc (1-ϵ) 1).indicator (fun a => ENNReal.ofReal ((m:ℝ)*(1-a)^(m-1)/ϵ^m)) := by
        funext a; unfold Set.indicator; split <;> simp
      unfold ν
      rw [hi,withDensity_apply _ measurableSet_Ioi,lintegral_indicator measurableSet_Icc,
        ← restrict_Ioc_eq_restrict_Icc,Measure.restrict_restrict measurableSet_Ioc,Set.Ioc_inter_Ioi]
    rw [he]
    by_cases hb : b ≤ 1
    · have hc : max (1-ϵ) b ∈ Set.Icc (1-ϵ) 1 := ⟨le_max_left _ _,max_le (by linarith) hb⟩
      rw [dens_integral hm h0 _ hc.2,← ra_tail hm h0 hc,measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      unfold μ
      rw [Measure.map_apply (ra_meas _ _) measurableSet_Ioi]
      rcases le_total (1-ϵ) b with h|h
      · rw [max_eq_right h]; rfl
      · rw [max_eq_left h]
        have he' := ra_tail hm h0 (show 1-ϵ ∈ Set.Icc (1-ϵ) 1 from ⟨le_rfl,by linarith⟩)
        rw [sub_sub_cancel,div_self h0.ne',one_pow] at he'
        apply le_antisymm
        · apply le_trans prob_le_one
          rw [measureReal_def] at he'
          apply le_of_eq
          exact ENNReal.ofReal_one.symm.trans ((congrArg ENNReal.ofReal he'.symm).trans
            (ENNReal.ofReal_toReal (measure_ne_top _ _)))
        · exact measure_mono (fun x hx => (h.trans_lt (show 1-ϵ < ra m ϵ x from hx)))
    · rw [Set.Ioc_eq_empty_of_le (le_trans (le_of_not_ge hb) (le_max_right _ _)),setLIntegral_empty]
      unfold μ
      rw [Measure.map_apply (ra_meas _ _) measurableSet_Ioi,measure_eq_zero_iff_ae_notMem]
      filter_upwards [unit_ae] with x hx
      exact not_lt_of_ge ((ra_mem (m := m) h0 hx).2.trans (le_of_not_ge hb))
  apply Measure.ext_of_Ioc μ ν
  intro a b hab
  have sub : Set.Ioi b ⊆ Set.Ioi a := fun _ hx => hab.trans hx
  rw [←Set.Ioi_sdiff_Ioi,measure_sdiff sub measurableSet_Ioi.nullMeasurableSet
    (measure_ne_top μ _),measure_sdiff sub measurableSet_Ioi.nullMeasurableSet
      (show ν (Set.Ioi b) ≠ ⊤ by rw [← ht]; exact measure_ne_top _ _),ht,ht]

theorem solution {n m : ℕ} (hm : 1 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (i : Fin n)
    (B : Finset (Fin m)) (hB : B ≠ ∅) :
    (∀ U : Fin n → Finset (Fin m) → ℝ, (∀ h C, U h C ∈ Set.Icc (0 : ℝ) 1) →
      discount ϵ U i B ∈ Set.Icc (1 - ϵ) 1) ∧
    (∀ b ∈ Set.Icc (1 - ϵ) 1,
      (discountMeasure n m).real {U | b < discount ϵ U i B} = ((1 - b) / ϵ) ^ m) ∧
    (discountMeasure n m).map (fun U => discount ϵ U i B) =
      volume.withDensity fun a => ENNReal.ofReal
        (if a ∈ Set.Icc (1 - ϵ) 1 then (m : ℝ) * (1 - a) ^ (m - 1) / ϵ ^ m else 0) := by
  refine ⟨fun U hU => disc_bound h0 U hU i B,?_,?_⟩
  · intro b hb
    exact (real_coord ϵ i hB (Set.Ioi b) measurableSet_Ioi).trans (ra_tail hm h0 hb)
  · have h : (fun U => discount ϵ U i B) = ra m ϵ ∘ (fun U => U i B) := by
      funext U; simp [discount,hB,ra]
    rw [h, ← Measure.map_map (ra_meas _ _) (coord_law i B).measurable,(coord_law i B).map_eq]
    exact density_map hm h0
