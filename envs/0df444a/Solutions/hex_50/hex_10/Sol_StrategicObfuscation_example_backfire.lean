-- Prove2me | solution 1 for StrategicObfuscation.example_backfire
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T15:04:16.305941+00:00
-- url     : https://prove2.me/submissions/f5c70524-0db1-4b2c-a71f-d24dffe63fb0

import Mathlib
import Definitions.hex_db.hex_94.Def_StrategicObfuscation_IsDetection
import Definitions.hex_88.hex_f2.Def_StrategicObfuscation_IsEffort
import Definitions.hex_41.hex_24.Def_StrategicObfuscation_IsEquilibriumFamily
import Definitions.hex_66.hex_4e.Def_StrategicObfuscation_equilibriumPayoff
import Definitions.hex_67.hex_88.Def_StrategicObfuscation_sigmaBarOne
import Definitions.hex_95.hex_ef.Def_StrategicObfuscation_sigmaBarTwo
import Definitions.hex_c4.hex_96.Def_StrategicObfuscation_conditionFiveLHS
import Definitions.hex_3e.hex_79.Def_StrategicObfuscation_examplePi
import Definitions.hex_2a.hex_b5.Def_StrategicObfuscation_exampleEffort
import Definitions.hex_d6.hex_5d.Def_StrategicObfuscation_exampleAlpha
import Definitions.hex_eb.hex_52.Def_StrategicObfuscation_exampleBelief

open Set StrategicObfuscation

private lemma exampleQ_zero : exampleQ 0 = 1 := by
  unfold exampleQ
  norm_num

private lemma exampleQ_mem_Icc {e : ℝ} : exampleQ e ∈ Icc (0 : ℝ) 1 := by
  unfold exampleQ
  split_ifs with h
  · have h0 : 0 ≤ Real.sqrt (2 * e) := Real.sqrt_nonneg _
    have h1 : Real.sqrt (2 * e) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith
    exact ⟨by linarith, by linarith⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma exampleQ_anti {e e' : ℝ} (hee' : e ≤ e') :
    exampleQ e' ≤ exampleQ e := by
  unfold exampleQ
  split_ifs with h1 h2
  · have : Real.sqrt (2 * e) ≤ Real.sqrt (2 * e') := Real.sqrt_le_sqrt (by linarith)
    linarith
  · linarith
  · have h1' : Real.sqrt (2 * e) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    linarith
  · exact le_rfl

private lemma exampleQ_sq_div_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exampleQ (x ^ 2 / 2) = 1 - x := by
  unfold exampleQ
  have hle : x ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  rw [if_pos hle]
  have h2 : 2 * (x ^ 2 / 2) = x ^ 2 := by ring
  rw [h2, Real.sqrt_sq hx0]

private lemma examplePi_isDetection : IsDetection examplePi where
  mem_Icc := fun σ hσ e _ => by
    have hq := exampleQ_mem_Icc (e := e)
    exact ⟨mul_nonneg hσ.1 hq.1, by unfold examplePi; nlinarith [hσ.1, hσ.2, hq.1, hq.2]⟩
  one_zero := by unfold examplePi; rw [exampleQ_zero]; ring
  strictMono_zero := fun σ _ σ' _ hlt => by unfold examplePi; rw [exampleQ_zero]; linarith
  mono_sigma := fun σ _ σ' _ hle e _ => by
    unfold examplePi
    exact mul_le_mul_of_nonneg_right hle (exampleQ_mem_Icc (e := e)).1
  anti_effort := fun σ hσ e e' _ hee' => by
    unfold examplePi
    exact mul_le_mul_of_nonneg_left (exampleQ_anti hee') hσ.1
  submodular := fun σ _ σ' _ hlt e e' _ hee' => by
    unfold examplePi
    have hq := exampleQ_anti hee'.le
    nlinarith
  submodular_strict := fun σ hσ σ' _ hlt e e' _ hee' hsep => by
    unfold examplePi at hsep ⊢
    have hq_lt : exampleQ e' < exampleQ e := by
      by_contra hge
      push Not at hge
      have := mul_le_mul_of_nonneg_left hge hσ.1
      linarith
    nlinarith

private lemma exampleEffort_isEffort : IsEffort examplePi 1 exampleEffort := by
  intro α hα σ hσ
  refine ⟨by unfold exampleEffort; positivity, ?_⟩
  intro e' he'
  have hασ0 : 0 ≤ α * σ := mul_nonneg hα.1 hσ.1
  have hασ1 : α * σ ≤ 1 := by nlinarith [hα.1, hα.2, hσ.1, hσ.2]
  have hq_star : exampleQ (exampleEffort α σ) = 1 - α * σ :=
    exampleQ_sq_div_two hασ0 hασ1
  unfold examplePi exampleEffort at hq_star ⊢
  rw [hq_star]
  unfold exampleQ
  split_ifs with hle
  · have hsq : Real.sqrt (2 * e') ^ 2 = 2 * e' := Real.sq_sqrt (by linarith)
    nlinarith [sq_nonneg (α * σ - Real.sqrt (2 * e'))]
  · nlinarith [sq_nonneg (α * σ - 1)]

private lemma sqrt2_bounds : (2 : ℝ) < 2 * Real.sqrt 2 ∧ 2 * Real.sqrt 2 < 3 := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma example_sigmaBarOne : sigmaBarOne exampleEffort = 0 := by
  have hset : {σ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) σ, exampleEffort 1 s = 0} = {0} := by
    ext σ
    simp only [mem_ofPred_eq, mem_Icc, mem_Ico, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, _⟩, hall⟩
      by_contra hne
      have hpos : 0 < σ := lt_of_le_of_ne h0 (Ne.symm hne)
      have h := hall (σ / 2) ⟨by linarith, by linarith⟩
      unfold exampleEffort at h
      nlinarith
    · rintro rfl
      exact ⟨⟨le_rfl, zero_le_one⟩, fun _ hs => by linarith [hs.1, hs.2]⟩
  unfold sigmaBarOne
  rw [hset, csSup_singleton]

private lemma example_gap {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    gap examplePi 6 1 (1 / 2) exampleEffort σ = (4 - 4 * σ - σ ^ 2) / 2 := by
  unfold gap examplePi exampleEffort
  rw [exampleQ_zero, one_mul, exampleQ_sq_div_two hσ.1 hσ.2]
  ring

private lemma example_sigmaBarTwo :
    sigmaBarTwo examplePi 6 1 (1 / 2) exampleEffort = 2 * Real.sqrt 2 - 2 := by
  have hb := sqrt2_bounds
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hset : {σ ∈ Icc (0 : ℝ) 1 | 0 < gap examplePi 6 1 (1 / 2) exampleEffort σ} =
      Ico 0 (2 * Real.sqrt 2 - 2) := by
    ext σ
    simp only [mem_ofPred_eq, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨hσ, hpos⟩
      rw [example_gap hσ] at hpos
      refine ⟨hσ.1, ?_⟩
      nlinarith
    · rintro ⟨h0, hlt⟩
      have hσ : σ ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
      refine ⟨hσ, ?_⟩
      rw [example_gap hσ]
      nlinarith
  unfold sigmaBarTwo
  rw [hset]
  have hr0 : (0 : ℝ) < 2 * Real.sqrt 2 - 2 := by linarith
  refine le_antisymm (csSup_le ⟨0, le_rfl, hr0⟩ (fun _ hx => hx.2.le)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hbdd : BddAbove (Ico (0 : ℝ) (2 * Real.sqrt 2 - 2)) := ⟨2 * Real.sqrt 2 - 2, fun _ hx => hx.2.le⟩
  have hmem : max 0 (2 * Real.sqrt 2 - 2 - ε / 2) ∈ Ico (0 : ℝ) (2 * Real.sqrt 2 - 2) :=
    ⟨le_max_left _ _, max_lt hr0 (by linarith)⟩
  have hle := le_csSup hbdd hmem
  linarith [le_max_right (0 : ℝ) (2 * Real.sqrt 2 - 2 - ε / 2)]

private lemma example_isEquilibriumFamily :
    IsEquilibriumFamily examplePi 6 1 (1 / 2) exampleEffort exampleAlpha exampleBelief := by
  have hb := sqrt2_bounds
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  intro σ hσ
  by_cases hle : σ ≤ 2 * Real.sqrt 2 - 2
  · have hα : exampleAlpha σ = 1 := by unfold exampleAlpha; rw [if_pos hle]
    have hσ_ne1 : σ ≠ 1 := by linarith
    have hπ0 : examplePi σ 0 = σ := by unfold examplePi; rw [exampleQ_zero]; ring
    have he : equilibriumEffort exampleEffort exampleAlpha σ = σ ^ 2 / 2 := by
      unfold equilibriumEffort exampleEffort; rw [hα]; ring
    have hπe : examplePi σ (equilibriumEffort exampleEffort exampleAlpha σ) = σ * (1 - σ) := by
      rw [he]; unfold examplePi; rw [exampleQ_sq_div_two hσ.1 hσ.2]
    have hD_pos : 0 < (1 - σ) * (1 / 2) + (1 - σ * (1 - σ)) * (1 / 2) := by
      nlinarith [hσ.1, hσ.2]
    have hQ : exampleBelief σ =
        (1 - σ) * (1 / 2) / ((1 - σ) * (1 / 2) + (1 - σ * (1 - σ)) * (1 / 2)) := by
      unfold exampleBelief
      rw [if_neg hσ_ne1]
      change (1 - σ) * (1 / 2) /
        ((1 - σ) * (1 / 2) + (1 - examplePi σ (equilibriumEffort exampleEffort exampleAlpha σ)) * (1 / 2)) = _
      rw [hπe]
    have hA_nn : 0 ≤ (1 - σ) * (1 / 2) := by linarith [hσ.2]
    have hB_nn : 0 ≤ (1 - σ * (1 - σ)) * (1 / 2) := by nlinarith [hσ.1, hσ.2]
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · rw [hα]; exact ⟨zero_le_one, le_rfl⟩
    · rw [hQ]
      exact ⟨div_nonneg hA_nn hD_pos.le, (div_le_one hD_pos).mpr (by linarith)⟩
    · rw [hπ0, hπe, hQ]
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf]
      exact div_mul_cancel₀ _ hD_pos.ne'
    · intro a ha
      rw [hα, hQ]
      have hQV : (1 - σ) * (1 / 2) /
          ((1 - σ) * (1 / 2) + (1 - σ * (1 - σ)) * (1 / 2)) * 6 - 1 ≥ 0 := by
        rw [ge_iff_le, sub_nonneg, div_mul_eq_mul_div, one_le_div hD_pos]
        nlinarith [hσ.1]
      nlinarith [ha.2]
  · push Not at hle
    by_cases hσ1 : σ = 1
    · subst hσ1
      have hα : exampleAlpha 1 = 0 := by
        unfold exampleAlpha
        rw [if_neg (by linarith)]
        norm_num
      have hQ : exampleBelief 1 = 0 := by unfold exampleBelief; rw [if_pos rfl]
      have he : equilibriumEffort exampleEffort exampleAlpha 1 = 0 := by
        unfold equilibriumEffort exampleEffort; rw [hα]; ring
      have hπ0 : examplePi 1 0 = 1 := by unfold examplePi; rw [exampleQ_zero]; ring
      refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · rw [hα]; exact ⟨le_rfl, zero_le_one⟩
      · rw [hQ]; exact ⟨le_rfl, zero_le_one⟩
      · rw [he, hπ0, hQ]; ring
      · intro a ha
        rw [hα, hQ]
        linarith [ha.1]
    · have hσ_lt1 : σ < 1 := lt_of_le_of_ne hσ.2 hσ1
      have hσ_pos : 0 < σ := by linarith
      have hα_eq : exampleAlpha σ = (4 - 4 * σ) / σ ^ 2 := by
        unfold exampleAlpha; rw [if_neg (not_le.mpr hle)]
      have hα_Icc : exampleAlpha σ ∈ Icc (0 : ℝ) 1 := by
        rw [hα_eq]
        refine ⟨div_nonneg (by linarith) (sq_nonneg σ), ?_⟩
        rw [div_le_one (sq_pos_of_pos hσ_pos)]
        nlinarith
      have hασ0 : 0 ≤ exampleAlpha σ * σ := mul_nonneg hα_Icc.1 hσ.1
      have hασ1 : exampleAlpha σ * σ ≤ 1 := by nlinarith [hα_Icc.1, hα_Icc.2, hσ.1, hσ.2]
      have hπ0 : examplePi σ 0 = σ := by unfold examplePi; rw [exampleQ_zero]; ring
      have hπe : examplePi σ (equilibriumEffort exampleEffort exampleAlpha σ) = 5 * σ - 4 := by
        unfold equilibriumEffort examplePi exampleEffort
        rw [exampleQ_sq_div_two hασ0 hασ1, hα_eq]
        field_simp [hσ_pos.ne']
        ring
      have hD_pos : 0 < (1 - σ) * (1 / 2) + (1 - (5 * σ - 4)) * (1 / 2) := by linarith
      have hQ : exampleBelief σ = 1 / 6 := by
        unfold exampleBelief
        rw [if_neg hσ1]
        change (1 - σ) * (1 / 2) /
          ((1 - σ) * (1 / 2) + (1 - examplePi σ (equilibriumEffort exampleEffort exampleAlpha σ)) * (1 / 2)) = _
        rw [hπe, div_eq_iff hD_pos.ne']
        ring
      refine ⟨rfl, hα_Icc, ?_, ?_, ?_⟩
      · rw [hQ]; constructor <;> norm_num
      · rw [hπ0, hπe, hQ]; ring
      · intro a _
        rw [hQ]
        linarith

theorem solution :
    IsDetection examplePi ∧
    IsEffort examplePi 1 exampleEffort ∧
    sigmaBarOne exampleEffort = 0 ∧
    sigmaBarTwo examplePi 6 1 (1 / 2) exampleEffort = 2 * Real.sqrt 2 - 2 ∧
    IsEquilibriumFamily examplePi 6 1 (1 / 2) exampleEffort exampleAlpha exampleBelief ∧
    (∀ σ ∈ Ioo (1 / 2 : ℝ) (2 * Real.sqrt 2 - 2),
      conditionFiveLHS examplePi (equilibriumEffort exampleEffort exampleAlpha) σ = 1 - 2 * σ ∧
      1 - 2 * σ < 0 ∧
      equilibriumPayoff examplePi 6 1 (1 / 2) exampleEffort exampleAlpha σ =
        2 + σ * (1 - σ) / 2) ∧
    equilibriumPayoff examplePi 6 1 (1 / 2) exampleEffort exampleAlpha (4 / 5) <
      equilibriumPayoff examplePi 6 1 (1 / 2) exampleEffort exampleAlpha (3 / 5) := by
  have hb := sqrt2_bounds
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hIoo : ∀ σ ∈ Ioo (1 / 2 : ℝ) (2 * Real.sqrt 2 - 2),
      conditionFiveLHS examplePi (equilibriumEffort exampleEffort exampleAlpha) σ = 1 - 2 * σ ∧
      1 - 2 * σ < 0 ∧
      equilibriumPayoff examplePi 6 1 (1 / 2) exampleEffort exampleAlpha σ =
        2 + σ * (1 - σ) / 2 := by
    intro σ hσ
    have hσ0 : 0 < σ := by linarith [hσ.1]
    have hσ1 : σ < 1 := by linarith [hσ.2]
    have hα_ev : ∀ᶠ s in nhds σ, exampleAlpha s = 1 := by
      filter_upwards [Iio_mem_nhds hσ.2] with s hs
      unfold exampleAlpha
      rw [if_pos hs.le]
    have he_ev : ∀ᶠ s in nhds σ, equilibriumEffort exampleEffort exampleAlpha s = s ^ 2 / 2 := by
      filter_upwards [hα_ev] with s hs
      unfold equilibriumEffort exampleEffort
      rw [hs]; ring
    have he_at : equilibriumEffort exampleEffort exampleAlpha σ = σ ^ 2 / 2 := he_ev.self_of_nhds
    have hderiv_e : deriv (equilibriumEffort exampleEffort exampleAlpha) σ = σ := by
      have hd : HasDerivAt (fun s : ℝ => s ^ 2 / 2) σ σ := by
        have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * σ) σ := by
          simpa using (hasDerivAt_pow 2 σ)
        simpa using h1.div_const 2
      rw [Filter.EventuallyEq.deriv_eq he_ev, hd.deriv]
    have hderiv_s : deriv (fun s => examplePi s (equilibriumEffort exampleEffort exampleAlpha σ)) σ =
        1 - σ := by
      have hq : exampleQ (equilibriumEffort exampleEffort exampleAlpha σ) = 1 - σ := by
        rw [he_at]
        exact exampleQ_sq_div_two hσ0.le hσ1.le
      have hfun : (fun s => examplePi s (equilibriumEffort exampleEffort exampleAlpha σ)) =
          fun s => s * (1 - σ) := by
        ext s; unfold examplePi; rw [hq]
      rw [hfun]
      have hd : HasDerivAt (fun s : ℝ => s * (1 - σ)) (1 - σ) σ := by
        simpa using (hasDerivAt_id σ).mul_const (1 - σ)
      exact hd.deriv
    have hderiv_e_pi : derivWithin (examplePi σ) (Ici 0)
        (equilibriumEffort exampleEffort exampleAlpha σ) = -1 := by
      rw [he_at]
      have he_pos : 0 < σ ^ 2 / 2 := by positivity
      have he_lt : σ ^ 2 / 2 < 1 / 2 := by nlinarith
      have hnhds : Ici (0 : ℝ) ∈ nhds (σ ^ 2 / 2) := Ioi_mem_nhds he_pos |> Filter.mem_of_superset <| Ioi_subset_Ici_self
      rw [derivWithin_of_mem_nhds hnhds]
      have hpi_ev : ∀ᶠ e in nhds (σ ^ 2 / 2), examplePi σ e = σ * (1 - Real.sqrt (2 * e)) := by
        filter_upwards [Iio_mem_nhds he_lt] with e he
        unfold examplePi exampleQ
        rw [if_pos he.le]
      rw [Filter.EventuallyEq.deriv_eq hpi_ev]
      have h2e_ne : 2 * (σ ^ 2 / 2) ≠ 0 := by nlinarith
      have hd2e : HasDerivAt (fun e : ℝ => 2 * e) 2 (σ ^ 2 / 2) := by
        simpa [mul_one] using (hasDerivAt_id' (σ ^ 2 / 2)).const_mul (2 : ℝ)
      have hdsqrt : HasDerivAt (fun e : ℝ => Real.sqrt (2 * e))
          (1 / (2 * Real.sqrt (2 * (σ ^ 2 / 2))) * 2) (σ ^ 2 / 2) :=
        (Real.hasDerivAt_sqrt h2e_ne).comp (σ ^ 2 / 2) hd2e
      have hd : HasDerivAt (fun e : ℝ => σ * (1 - Real.sqrt (2 * e)))
          (σ * (0 - 1 / (2 * Real.sqrt (2 * (σ ^ 2 / 2))) * 2)) (σ ^ 2 / 2) :=
        ((hasDerivAt_const (σ ^ 2 / 2) (1 : ℝ)).sub hdsqrt).const_mul σ
      rw [hd.deriv]
      have hsqrt_val : Real.sqrt (2 * (σ ^ 2 / 2)) = σ := by
        have : 2 * (σ ^ 2 / 2) = σ ^ 2 := by ring
        rw [this, Real.sqrt_sq hσ0.le]
      rw [hsqrt_val]
      field_simp [hσ0.ne']
      ring
    have hcond5 : conditionFiveLHS examplePi (equilibriumEffort exampleEffort exampleAlpha) σ =
        1 - 2 * σ := by
      unfold conditionFiveLHS
      rw [hderiv_s, hderiv_e_pi, hderiv_e]
      ring
    have hpayoff : equilibriumPayoff examplePi 6 1 (1 / 2) exampleEffort exampleAlpha σ =
        2 + σ * (1 - σ) / 2 := by
      have hα : exampleAlpha σ = 1 := hα_ev.self_of_nhds
      unfold equilibriumPayoff sponsorPayoff
      rw [hα, he_at]
      unfold examplePi
      rw [exampleQ_zero, exampleQ_sq_div_two hσ0.le hσ1.le]
      ring
    exact ⟨hcond5, by linarith [hσ.1], hpayoff⟩
  refine ⟨examplePi_isDetection, exampleEffort_isEffort, example_sigmaBarOne,
    example_sigmaBarTwo, example_isEquilibriumFamily, hIoo, ?_⟩
  have h35 : (3 / 5 : ℝ) ∈ Ioo (1 / 2 : ℝ) (2 * Real.sqrt 2 - 2) := by
    constructor <;> nlinarith
  have h45 : (4 / 5 : ℝ) ∈ Ioo (1 / 2 : ℝ) (2 * Real.sqrt 2 - 2) := by
    constructor <;> nlinarith
  rw [(hIoo (4 / 5) h45).2.2, (hIoo (3 / 5) h35).2.2]
  norm_num
