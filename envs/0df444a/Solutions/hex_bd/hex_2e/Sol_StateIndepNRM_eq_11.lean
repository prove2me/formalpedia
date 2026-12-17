-- Prove2me | solution 1 for StateIndepNRM.eq_11
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T16:43:58.857036+00:00
-- url     : https://prove2.me/submissions/6f3e6f75-41b0-4616-947f-08ea7ea6a91a

import Mathlib
import Definitions.hex_99.hex_ea.Def_StateIndepNRM_mtsPolicy
import Theorems.hex_9e.hex_e9.Thm_StateIndepNRM_eq_12

open MeasureTheory ProbabilityTheory Set StateIndepNRM
open scoped NNReal

private lemma productStockoutTime_mem_Icc {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (n : Fin N) (X : Fin N → ℝ → Ω → ℕ) (ω : Ω) :
    productStockoutTime T l n X ω ∈ Icc 0 T := by
  unfold productStockoutTime
  split_ifs with h
  · set S : Set ℝ := {t ∈ Icc 0 T | fluidStock T l n ≤ X n t ω}
    have hT_mem : T ∈ S := ⟨⟨hT.le, le_rfl⟩, h⟩
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    exact ⟨le_csInf ⟨T, hT_mem⟩ fun t ht => ht.1.1, csInf_le hbdd hT_mem⟩
  · exact ⟨hT.le, le_rfl⟩

private lemma productStockoutTime_le_iff {N : ℕ} {Ω : Type} {T : ℝ} (hT : 0 < T)
    (l : ℝ → Fin N → ℝ) (n : Fin N) (X : Fin N → ℝ → Ω → ℕ)
    (hpath : ∀ n ω, IsCountingPath T (fun t => X n t ω))
    (ω : Ω) {u : ℝ} (hu : u ∈ Ico 0 T) :
    productStockoutTime T l n X ω ≤ u ↔ fluidStock T l n ≤ X n u ω := by
  unfold productStockoutTime
  constructor
  · intro hle
    by_cases hT_cond : fluidStock T l n ≤ X n T ω
    · simp only [hT_cond, ↓reduceIte] at hle
      set S : Set ℝ := {t ∈ Icc 0 T | fluidStock T l n ≤ X n t ω}
      have hT_mem : T ∈ S := ⟨⟨hT.le, le_rfl⟩, hT_cond⟩
      have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
      have hcont := (hpath n ω).rightCont u hu
      have hev : {t | X n t ω = X n u ω} ∈ nhdsWithin u (Ici u) :=
        hcont.eventually (discreteTopology_iff_singleton_mem_nhds.mp inferInstance (X n u ω))
      rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hball⟩
      have hlt_inf : sInf S < u + δ := lt_of_le_of_lt hle (by linarith)
      obtain ⟨t, ⟨ht_Icc, hnt⟩, ht_lt⟩ := (csInf_lt_iff hbdd ⟨T, hT_mem⟩).mp hlt_inf
      by_cases htu : t ≤ u
      · exact le_trans hnt ((hpath n ω).mono ht_Icc ⟨hu.1, hu.2.le⟩ htu)
      · have hut : u ≤ t := le_of_not_ge htu
        have heq : X n t ω = X n u ω := hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hut)]; linarith, hut⟩
        rwa [heq] at hnt
    · simp only [hT_cond, ↓reduceIte] at hle
      linarith [hu.2]
  · intro hn
    have hT_cond : fluidStock T l n ≤ X n T ω :=
      le_trans hn ((hpath n ω).mono ⟨hu.1, hu.2.le⟩ ⟨hT.le, le_rfl⟩ hu.2.le)
    simp only [hT_cond, ↓reduceIte]
    set S : Set ℝ := {t ∈ Icc 0 T | fluidStock T l n ≤ X n t ω}
    have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    exact csInf_le hbdd ⟨⟨hu.1, hu.2.le⟩, hn⟩

private lemma measurable_productStockoutTime {N : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
    {T : ℝ} (hT : 0 < T) (l : ℝ → Fin N → ℝ) (n : Fin N)
    (𝓕 : Filtration (Icc (0 : ℝ) T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (P : Measure Ω) (hX : IsPoissonDemand T l 𝓕 X P) :
    Measurable (productStockoutTime T l n X) := by
  refine measurable_of_Iic fun u => ?_
  by_cases hu0 : u < 0
  · have hempty : productStockoutTime T l n X ⁻¹' Iic u = ∅ := by
      ext ω
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      linarith [(productStockoutTime_mem_Icc hT l n X ω).1]
    rw [hempty]
    exact MeasurableSet.empty
  · push Not at hu0
    by_cases huT : T ≤ u
    · have huniv : productStockoutTime T l n X ⁻¹' Iic u = univ := by
        ext ω
        simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
        exact le_trans (productStockoutTime_mem_Icc hT l n X ω).2 huT
      rw [huniv]
      exact MeasurableSet.univ
    · push Not at huT
      have hu : u ∈ Ico 0 T := ⟨hu0, huT⟩
      have hset : productStockoutTime T l n X ⁻¹' Iic u =
          {ω | fluidStock T l n ≤ X n u ω} := by
        ext ω
        simp only [mem_preimage, mem_Iic]
        exact productStockoutTime_le_iff hT l n X hX.path ω hu
      rw [hset]
      have hmeas_n : Measurable (fun ω => X n u ω) :=
        ((hX.adapted n ⟨u, hu.1, hu.2.le⟩).mono (𝓕.le ⟨u, hu.1, hu.2.le⟩)).measurable
      exact hmeas_n measurableSet_Ici

theorem solution {M N : ℕ} (I : Instance M N) (l : ℝ → Fin N → ℝ) (hl : IsDetOptimal I l)
    (lo : Fin N → ℝ) (hlo : ∀ n, 0 < lo n)
    (hlol : ∀ n, ∀ t ∈ Icc 0 I.T, lo n ≤ l t n)
    {Ω : Type} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (𝓕 : Filtration (Icc (0 : ℝ) I.T) mΩ) (X : Fin N → ℝ → Ω → ℕ)
    (hX : IsPoissonDemand I.T l 𝓕 X P)
    (n : Fin N) (T' : ℝ) (hT' : T' ∈ Icc 0 I.T)
    (hD : ∫ t in (0 : ℝ)..T', l t n = fluidStock I.T l n) :
    ∫ ω, max (I.T - productStockoutTime I.T l n X ω) 0 ∂P ≤
      (∫ t in (0 : ℝ)..T', Real.exp (-((∫ v in t..T', l v n) ^ 2 /
        (2 * ∫ v in (0 : ℝ)..T', l v n)))) + 1 / lo n := by
  let τ : Ω → ℝ := productStockoutTime I.T l n X
  have hτ_mem : ∀ ω, τ ω ∈ Icc 0 I.T := productStockoutTime_mem_Icc I.T_pos l n X
  have hτ_meas : Measurable τ := measurable_productStockoutTime I.T_pos l n 𝓕 X P hX
  -- Step 1: Fubini / Layer Cake: E[max (T - τ) 0] = ∫₀ᵀ P(τ ≤ t) dt
  let μT : Measure ℝ := volume.restrict (Ioc 0 I.T)
  have : IsFiniteMeasure μT := ⟨by simp [μT, Real.volume_Ioc]⟩
  let A : Set (ℝ × Ω) := {p | τ p.2 ≤ p.1}
  have hA_meas : MeasurableSet A := by
    have : A = (fun p : ℝ × Ω => p.1 - τ p.2) ⁻¹' Ici 0 := by
      ext p; simp [A, sub_nonneg]
    rw [this]
    exact (measurable_fst.sub (hτ_meas.comp measurable_snd)) measurableSet_Ici
  let f : ℝ × Ω → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator hA_meas
  have hf_int : Integrable f (μT.prod P) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ A <;> simp [f, hp]
  have hfubini : ∫ ω, (∫ t, f (t, ω) ∂μT) ∂P = ∫ t, (∫ ω, f (t, ω) ∂P) ∂μT := by
    rw [← integral_prod_symm f hf_int, integral_prod f hf_int]
  have hinner_ω : ∀ ω, ∫ t, f (t, ω) ∂μT = max (I.T - τ ω) 0 := by
    intro ω
    have hmem := hτ_mem ω
    have hsub : 0 ≤ I.T - τ ω := sub_nonneg.mpr hmem.2
    rw [max_eq_left hsub]
    have hfeq : (fun t => f (t, ω)) = (Ici (τ ω)).indicator (fun _ => (1 : ℝ)) := by
      ext t; by_cases h : τ ω ≤ t <;> simp [f, A, h]
    rw [hfeq, integral_indicator measurableSet_Ici]
    simp only [setIntegral_const, smul_eq_mul, mul_one]
    have hvol : μT (Ici (τ ω)) = ENNReal.ofReal (I.T - τ ω) := by
      rw [Measure.restrict_apply measurableSet_Ici]
      apply le_antisymm
      · calc volume (Ici (τ ω) ∩ Ioc 0 I.T)
            ≤ volume (Icc (τ ω) I.T) := measure_mono fun t ht => ⟨ht.1, ht.2.2⟩
          _ = ENNReal.ofReal (I.T - τ ω) := Real.volume_Icc
      · calc ENNReal.ofReal (I.T - τ ω)
            = volume (Ioc (τ ω) I.T) := Real.volume_Ioc.symm
          _ ≤ volume (Ici (τ ω) ∩ Ioc 0 I.T) :=
              measure_mono fun t ht => ⟨ht.1.le, ⟨lt_of_le_of_lt hmem.1 ht.1, ht.2⟩⟩
    rw [Measure.real, hvol, ENNReal.toReal_ofReal hsub]
  let g : ℝ → ℝ := fun t => P.real {ω | τ ω ≤ t}
  have hinner_t : ∀ t, ∫ ω, f (t, ω) ∂P = g t := by
    intro t
    have hfeq : (fun ω => f (t, ω)) = {ω | τ ω ≤ t}.indicator (fun _ => (1 : ℝ)) := by
      ext ω; by_cases h : τ ω ≤ t <;> simp [f, A, h]
    have hS : MeasurableSet {ω | τ ω ≤ t} := hτ_meas measurableSet_Iic
    rw [hfeq, integral_indicator hS]
    simp [setIntegral_const, g]
  have hlayer : ∫ ω, max (I.T - τ ω) 0 ∂P = ∫ t in (0 : ℝ)..I.T, g t := by
    calc ∫ ω, max (I.T - τ ω) 0 ∂P
        = ∫ ω, (∫ t, f (t, ω) ∂μT) ∂P := by simp_rw [hinner_ω]
      _ = ∫ t, (∫ ω, f (t, ω) ∂P) ∂μT := hfubini
      _ = ∫ t in Ioc 0 I.T, g t := by simp_rw [hinner_t]; rfl
      _ = ∫ t in (0 : ℝ)..I.T, g t := (intervalIntegral.integral_of_le I.T_pos.le).symm
  -- Step 2: Split [0, T] at T'
  have hg_int_T : IntervalIntegrable g volume 0 I.T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le I.T_pos.le]
    have h1 : Integrable (fun t => ∫ ω, f (t, ω) ∂P) μT := hf_int.integral_prod_left
    exact h1.congr (Filter.Eventually.of_forall hinner_t)
  have hprob_le : ∀ s : Set Ω, P.real s ≤ 1 := fun s => by
    rw [Measure.real]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P))).trans (by simp)
  have hg_int1 : IntervalIntegrable g volume 0 T' :=
    hg_int_T.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le I.T_pos.le] using hT'))
  have hg_int2 : IntervalIntegrable g volume T' I.T :=
    hg_int_T.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le I.T_pos.le] using hT'))
  rw [hlayer, ← intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2]
  -- Step 3: Bound tail integral ∫_{T'}^T g t dt ≤ 1 / lo n
  have htail : ∫ t in T'..I.T, g t ≤ 1 / lo n := by
    have hg_le1 : ∫ t in T'..I.T, g t ≤ I.T - T' := by
      have h1 := intervalIntegral.integral_mono_on hT'.2 hg_int2 intervalIntegrable_const
        fun t _ => hprob_le _
      simpa using h1
    have hl_int1 : IntervalIntegrable (fun t => l t n) volume 0 T' :=
      (hl.feasible.integrable n).mono_set
        (uIcc_subset_uIcc_left (by simpa [uIcc_of_le I.T_pos.le] using hT'))
    have hl_int2 : IntervalIntegrable (fun t => l t n) volume T' I.T :=
      (hl.feasible.integrable n).mono_set
        (uIcc_subset_uIcc_right (by simpa [uIcc_of_le I.T_pos.le] using hT'))
    have hadd_l := intervalIntegral.integral_add_adjacent_intervals hl_int1 hl_int2
    have hlo_le : lo n * (I.T - T') ≤ ∫ t in T'..I.T, l t n := by
      have h1 := intervalIntegral.integral_mono_on hT'.2 intervalIntegrable_const hl_int2
        fun t ht => hlol n t ⟨le_trans hT'.1 ht.1, ht.2⟩
      simpa [mul_comm] using h1
    have hdiff_lt : ∫ t in T'..I.T, l t n < 1 := by
      have hfl : ∫ t in (0 : ℝ)..I.T, l t n < (fluidStock I.T l n : ℝ) + 1 :=
        Nat.lt_floor_add_one (∫ t in (0 : ℝ)..I.T, l t n)
      linarith
    have hTT' : I.T - T' ≤ 1 / lo n := by
      rw [le_div_iff₀ (hlo n)]
      linarith
    exact le_trans hg_le1 hTT'
  -- Step 4: Bound main integral ∫₀^{T'} g t dt using eq_12
  let h : ℝ → ℝ := fun t =>
    Real.exp (-((∫ v in t..T', l v n) ^ 2 / (2 * ∫ v in (0 : ℝ)..T', l v n)))
  have hmain : ∫ t in (0 : ℝ)..T', g t ≤ ∫ t in (0 : ℝ)..T', h t := by
    by_cases hT'0 : T' = 0
    · simp [hT'0]
    · have hT'_pos : 0 < T' := lt_of_le_of_ne hT'.1 (Ne.symm hT'0)
      have hl_int1 : IntervalIntegrable (fun v => l v n) volume 0 T' :=
        (hl.feasible.integrable n).mono_set
          (uIcc_subset_uIcc_left (by simpa [uIcc_of_le I.T_pos.le] using hT'))
      -- Show h is continuous on [0, T'], hence IntervalIntegrable
      have hprim_cont : ContinuousOn (fun t => ∫ v in (0 : ℝ)..t, l v n) (Icc 0 T') := by
        have hint_Icc : IntegrableOn (fun v => l v n) (uIcc 0 T') volume := by
          rw [uIcc_of_le hT'.1]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT'.1).mp hl_int1
        have hc := intervalIntegral.continuousOn_primitive_interval hint_Icc
        rwa [uIcc_of_le hT'.1] at hc
      have htail_eq : ∀ t ∈ Icc 0 T',
          ∫ v in t..T', l v n = (∫ v in (0 : ℝ)..T', l v n) - ∫ v in (0 : ℝ)..t, l v n := by
        intro t ht
        have ha : IntervalIntegrable (fun v => l v n) volume 0 t :=
          hl_int1.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hT'.1] using ht))
        have hb : IntervalIntegrable (fun v => l v n) volume t T' :=
          hl_int1.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hT'.1] using ht))
        linarith [intervalIntegral.integral_add_adjacent_intervals ha hb]
      have hh_cont : ContinuousOn h (Icc 0 T') := by
        have h1 : ContinuousOn (fun t =>
            Real.exp (-((((∫ v in (0 : ℝ)..T', l v n) - ∫ v in (0 : ℝ)..t, l v n) ^ 2) /
              (2 * ∫ v in (0 : ℝ)..T', l v n)))) (Icc 0 T') :=
          Real.continuous_exp.comp_continuousOn
            ((((continuousOn_const.sub hprim_cont).pow 2).div_const _).neg)
        exact h1.congr fun t ht => by simp [h, htail_eq t ht]
      have hh_int : IntervalIntegrable h volume 0 T' := hh_cont.intervalIntegrable_of_Icc hT'.1
      refine intervalIntegral.integral_mono_on hT'.1 hg_int1 hh_int fun t ht => ?_
      -- Case split on t = 0, t = T', or 0 < t < T'
      by_cases htT' : t = T'
      · subst htT'
        have hh1 : h t = 1 := by simp [h]
        rw [hh1]
        exact hprob_le _
      · have ht_lt_T' : t < T' := lt_of_le_of_ne ht.2 htT'
        have ht_Ico : t ∈ Ico 0 I.T := ⟨ht.1, lt_of_lt_of_le ht_lt_T' hT'.2⟩
        have hset_eq : {ω | τ ω ≤ t} = {ω | fluidStock I.T l n ≤ X n t ω} := by
          ext ω; exact productStockoutTime_le_iff I.T_pos l n X hX.path ω ht_Ico
        by_cases ht0 : t = 0
        · subst ht0
          have hD_pos : 0 < (fluidStock I.T l n : ℝ) := by
            rw [← hD]
            have hlo_T' : lo n * T' ≤ ∫ v in (0 : ℝ)..T', l v n := by
              have h1 := intervalIntegral.integral_mono_on hT'.1 intervalIntegrable_const hl_int1
                fun v hv => hlol n v ⟨hv.1, le_trans hv.2 hT'.2⟩
              simpa [mul_comm] using h1
            exact lt_of_lt_of_le (mul_pos (hlo n) hT'_pos) hlo_T'
          have hD_nat : 0 < fluidStock I.T l n := Nat.cast_pos.mp hD_pos
          have hempty : {ω | τ ω ≤ 0} = ∅ := by
            rw [hset_eq]
            ext ω
            simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            rw [(hX.path n ω).zero]
            exact hD_nat
          have hg0 : g 0 = 0 := by simp [g, hempty]
          rw [hg0]
          exact Real.exp_nonneg _
        · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          -- 0 < t < T': apply StateIndepNRM.eq_12
          let r_real : ℝ := ∫ v in (0 : ℝ)..t, l v n
          let x : ℝ := ∫ v in t..T', l v n
          have ha : IntervalIntegrable (fun v => l v n) volume 0 t :=
            hl_int1.mono_set (uIcc_subset_uIcc_left (by simpa [uIcc_of_le hT'.1] using ht))
          have hb : IntervalIntegrable (fun v => l v n) volume t T' :=
            hl_int1.mono_set (uIcc_subset_uIcc_right (by simpa [uIcc_of_le hT'.1] using ht))
          have hr_pos_real : 0 < r_real := by
            have h1 := intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const ha
              fun v hv => hlol n v ⟨hv.1, le_trans hv.2 (le_trans ht.2 hT'.2)⟩
            have h2 : lo n * t ≤ r_real := by simpa [r_real, mul_comm] using h1
            exact lt_of_lt_of_le (mul_pos (hlo n) ht_pos) h2
          have hx_nonneg : 0 ≤ x := by
            have h1 := intervalIntegral.integral_mono_on ht.2 intervalIntegrable_const hb
              fun v hv => hlol n v ⟨le_trans ht.1 hv.1, le_trans hv.2 hT'.2⟩
            have h2 : lo n * (T' - t) ≤ x := by simpa [x, mul_comm] using h1
            exact le_trans (mul_nonneg (hlo n).le (sub_nonneg.mpr ht.2)) h2
          have hrx : r_real + x = ∫ v in (0 : ℝ)..T', l v n :=
            intervalIntegral.integral_add_adjacent_intervals ha hb
          let r : ℝ≥0 := Real.toNNReal r_real
          have hr_coe : (r : ℝ) = r_real := Real.coe_toNNReal r_real hr_pos_real.le
          have hr_pos : 0 < r := by
            rw [← NNReal.coe_pos, hr_coe]; exact hr_pos_real
          -- Connect P.real {ω | D_n ≤ X n t ω} to (poissonMeasure r).real {j | r + x ≤ j}
          have hlaw := hX.increment_law n ⟨0, le_rfl, I.T_pos.le⟩ ⟨t, ht_Ico.1, ht_Ico.2.le⟩ ht.1
          have hsub_zero : (fun ω => X n t ω - X n 0 ω) = fun ω => X n t ω := by
            ext ω; simp [(hX.path n ω).zero]
          rw [hsub_zero] at hlaw
          have hmeas_Xt : Measurable (fun ω => X n t ω) :=
            ((hX.adapted n ⟨t, ht_Ico.1, ht_Ico.2.le⟩).mono
              (𝓕.le ⟨t, ht_Ico.1, ht_Ico.2.le⟩)).measurable
          let B : Set ℕ := {j : ℕ | (r : ℝ) + x ≤ (j : ℝ)}
          have hpre : (fun ω => X n t ω) ⁻¹' B = {ω | fluidStock I.T l n ≤ X n t ω} := by
            ext ω
            simp only [mem_preimage, B, mem_ofPred_eq, hr_coe, hrx, hD, Nat.cast_le]
          have hP_eq : g t = (poissonMeasure r).real B := by
            change P.real {ω | τ ω ≤ t} = (poissonMeasure r).real B
            rw [hset_eq, ← hpre, Measure.real, Measure.real]
            rw [← Measure.map_apply hmeas_Xt (MeasurableSet.of_discrete (s := B)), hlaw]
          rw [hP_eq]
          have h12 := StateIndepNRM.eq_12 r hr_pos x hx_nonneg
          simpa [B, h, hr_coe, hrx, x] using h12
  linarith
