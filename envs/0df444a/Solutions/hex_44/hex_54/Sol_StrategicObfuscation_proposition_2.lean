-- Prove2me | solution 1 for StrategicObfuscation.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T15:04:57.058498+00:00
-- url     : https://prove2.me/submissions/91019aec-06ce-46d4-a787-c6c5b3b9a7bd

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
import Theorems.hex_83.hex_98.Thm_StrategicObfuscation_proposition_1
import Theorems.hex_1d.hex_88.Thm_StrategicObfuscation_no_obfuscation_equilibria
import Theorems.hex_ae.hex_3f.Thm_StrategicObfuscation_obfuscation_equilibria
import Theorems.hex_02.hex_fa.Thm_StrategicObfuscation_payoff_formulas
import Theorems.hex_50.hex_10.Thm_StrategicObfuscation_example_backfire

open Set StrategicObfuscation

private lemma sigmaBarOne_mem_Icc' (E : ℝ → ℝ → ℝ) : sigmaBarOne E ∈ Icc (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ {σ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) σ, E 1 s = 0} :=
    ⟨⟨le_rfl, zero_le_one⟩, fun _ hs => by linarith [hs.1, hs.2]⟩
  have hbdd : BddAbove {σ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) σ, E 1 s = 0} :=
    ⟨1, fun _ hx => hx.1.2⟩
  exact ⟨le_csSup hbdd h0, csSup_le ⟨0, h0⟩ (fun _ hx => hx.1.2)⟩

private lemma sigmaBarTwo_nonneg' (π : ℝ → ℝ → ℝ) (V c p : ℝ) (E : ℝ → ℝ → ℝ) :
    0 ≤ sigmaBarTwo π V c p E := by
  unfold sigmaBarTwo
  by_cases hne : {σ ∈ Icc (0 : ℝ) 1 | 0 < gap π V c p E σ}.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hbdd : BddAbove {σ ∈ Icc (0 : ℝ) 1 | 0 < gap π V c p E σ} :=
      ⟨1, fun _ hy => hy.1.2⟩
    exact hx.1.1.trans (le_csSup hbdd hx)
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, Real.sSup_empty]

private lemma payoff_at_one {V c p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {αS QS : ℝ → ℝ}
    (hc : 0 < c) (hp1 : p < 1) (hπ : IsDetection π)
    (hfam : IsEquilibriumFamily π V c p E αS QS) :
    equilibriumPayoff π V c p E αS 1 = p * (V - c) * π 1 0 := by
  have heq := hfam 1 ⟨zero_le_one, le_rfl⟩
  have hb := heq.bayes
  rw [hπ.one_zero] at hb
  have hprod : QS 1 * (1 - π 1 (equilibriumEffort E αS 1)) * (1 - p) = 0 := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  have hzero : QS 1 * (1 - π 1 (equilibriumEffort E αS 1)) = 0 :=
    (mul_eq_zero.mp hprod).resolve_right h1p
  unfold equilibriumPayoff sponsorPayoff
  rw [hπ.one_zero]
  rcases mul_eq_zero.mp hzero with hQ0 | hπ1
  · have hα0 : αS 1 = 0 := by
      have hopt := heq.optimal 0 ⟨le_rfl, zero_le_one⟩
      rw [hQ0] at hopt
      have hαnn := heq.mem_alpha.1
      nlinarith
    rw [hα0]; ring
  · rw [hπ1]; ring

private lemma deriv_nonneg_of_monotoneOn_Ioo_left {f : ℝ → ℝ} {a σ : ℝ}
    (ha : a < σ) (hmono : MonotoneOn f (Ioo a σ)) :
    0 ≤ deriv f σ := by
  by_cases hdiff : DifferentiableAt ℝ f σ
  · have hle : ∀ x ∈ Ioo a σ, f x ≤ f σ := by
      intro x hx
      have htend : Filter.Tendsto f (nhdsWithin σ (Ioo x σ)) (nhds (f σ)) :=
        hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have : (nhdsWithin σ (Ioo x σ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hx.2.ne]
        exact ⟨hx.2.le, le_rfl⟩
      exact ge_of_tendsto htend (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hmono hx ⟨hx.1.trans hy.1, hy.2⟩ hy.1.le)
    have hslope : Filter.Tendsto (slope f σ)
        (nhdsWithin σ (Ioo a σ)) (nhds (deriv f σ)) := by
      have hsub : Ioo a σ ⊆ {σ}ᶜ := fun x hx => ne_of_lt hx.2
      exact (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
        (nhdsWithin_mono σ hsub)
    have : (nhdsWithin σ (Ioo a σ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ha.ne]
      exact ⟨ha.le, le_rfl⟩
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, div_eq_inv_mul]
    have hnum : f x - f σ ≤ 0 := sub_nonpos.mpr (hle x hx)
    have hden : (x - σ)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hx.2.le)
    exact mul_nonneg_of_nonpos_of_nonpos hden hnum
  · rw [deriv_zero_of_not_differentiableAt hdiff]

private lemma deriv_nonneg_of_monotoneOn_Ioo_right {f : ℝ → ℝ} {σ b : ℝ}
    (hb : σ < b) (hmono : MonotoneOn f (Ioo σ b)) :
    0 ≤ deriv f σ := by
  by_cases hdiff : DifferentiableAt ℝ f σ
  · have hle : ∀ x ∈ Ioo σ b, f σ ≤ f x := by
      intro x hx
      have htend : Filter.Tendsto f (nhdsWithin σ (Ioo σ x)) (nhds (f σ)) :=
        hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have : (nhdsWithin σ (Ioo σ x)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hx.1.ne]
        exact ⟨le_rfl, hx.1.le⟩
      exact le_of_tendsto htend (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact hmono ⟨hy.1, hy.2.trans hx.2⟩ hx hy.2.le)
    have hslope : Filter.Tendsto (slope f σ)
        (nhdsWithin σ (Ioo σ b)) (nhds (deriv f σ)) := by
      have hsub : Ioo σ b ⊆ {σ}ᶜ := fun x hx => ne_of_gt hx.1
      exact (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
        (nhdsWithin_mono σ hsub)
    have : (nhdsWithin σ (Ioo σ b)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hb.ne]
      exact ⟨le_rfl, hb.le⟩
    refine ge_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field, div_eq_inv_mul]
    have hnum : 0 ≤ f x - f σ := sub_nonneg.mpr (hle x hx)
    have hden : 0 ≤ (x - σ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hx.1.le)
    exact mul_nonneg hden hnum
  · rw [deriv_zero_of_not_differentiableAt hdiff]

private lemma hasDerivAt_pi_comp {π : ℝ → ℝ → ℝ} {eS : ℝ → ℝ} {σ : ℝ}
    (hσ : σ ∈ Ioo (0 : ℝ) 1)
    (heS_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ eS s)
    (heS_diff : DifferentiableAt ℝ eS σ)
    (hπ_diff : DifferentiableWithinAt ℝ (Function.uncurry π) (Icc 0 1 ×ˢ Ici 0) (σ, eS σ)) :
    HasDerivAt (fun s => π s (eS s)) (conditionFiveLHS π eS σ) σ := by
  set S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Ici 0
  set L : ℝ × ℝ →L[ℝ] ℝ := fderivWithin ℝ (Function.uncurry π) S (σ, eS σ)
  have hL : HasFDerivWithinAt (Function.uncurry π) L S (σ, eS σ) := hπ_diff.hasFDerivWithinAt
  have hσ_Icc : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2.le⟩
  have heSσ_nn : 0 ≤ eS σ := heS_nn σ hσ_Icc
  -- Total derivative along s ↦ (s, eS s)
  have hγ_total : HasDerivAt (fun s => (s, eS s)) ((1 : ℝ), deriv eS σ) σ :=
    (hasDerivAt_id σ).prodMk heS_diff.hasDerivAt
  have hmaps_total : ∀ᶠ s in nhds σ, (s, eS s) ∈ S := by
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with s hs
    exact ⟨⟨hs.1.le, hs.2.le⟩, heS_nn s ⟨hs.1.le, hs.2.le⟩⟩
  have htot : HasDerivAt (fun s => π s (eS s)) (L (1, deriv eS σ)) σ := by
    have h1 := hL.comp_hasDerivAt σ hγ_total hmaps_total
    simpa [Function.comp_def, Function.uncurry] using h1
  -- Partial derivative in σ along s ↦ (s, eS σ)
  have hγ_s : HasDerivAt (fun s => (s, eS σ)) ((1 : ℝ), (0 : ℝ)) σ :=
    (hasDerivAt_id σ).prodMk (hasDerivAt_const σ (eS σ))
  have hmaps_s : ∀ᶠ s in nhds σ, (s, eS σ) ∈ S := by
    filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with s hs
    exact ⟨⟨hs.1.le, hs.2.le⟩, heSσ_nn⟩
  have hds : HasDerivAt (fun s => π s (eS σ)) (L (1, 0)) σ := by
    have h1 := hL.comp_hasDerivAt σ hγ_s hmaps_s
    simpa [Function.comp_def, Function.uncurry] using h1
  -- Partial derivative in e within Ici 0 along e ↦ (σ, e)
  have hγ_e : HasDerivWithinAt (fun e => (σ, e)) ((0 : ℝ), (1 : ℝ)) (Ici 0) (eS σ) :=
    ((hasDerivAt_const (eS σ) σ).prodMk (hasDerivAt_id (eS σ))).hasDerivWithinAt
  have hmaps_e : MapsTo (fun e => (σ, e)) (Ici 0) S := fun e he => ⟨hσ_Icc, he⟩
  have hde : HasDerivWithinAt (π σ) (L (0, 1)) (Ici 0) (eS σ) := by
    have h1 := hL.comp_hasDerivWithinAt (eS σ) hγ_e hmaps_e
    simpa [Function.comp_def, Function.uncurry] using h1
  have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) (eS σ) := uniqueDiffOn_Ici 0 (eS σ) heSσ_nn
  have hL10 : deriv (fun s => π s (eS σ)) σ = L (1, 0) := hds.deriv
  have hL01 : derivWithin (π σ) (Ici 0) (eS σ) = L (0, 1) := hde.derivWithin huniq
  have hlin : L (1, deriv eS σ) = L (1, 0) + L (0, 1) * deriv eS σ := by
    have hpair : ((1 : ℝ), deriv eS σ) = ((1 : ℝ), (0 : ℝ)) + deriv eS σ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hpair, map_add, map_smul, smul_eq_mul, mul_comm]
  unfold conditionFiveLHS
  rw [hL10, hL01, ← hlin]
  exact htot

theorem solution :
    (∀ (V c g p : ℝ) (π : ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (αS QS : ℝ → ℝ),
      0 < c → c < V → 0 < g → 0 < p → p < 1 → IsDetection π → IsEffort π g E →
      IsEquilibriumFamily π V c p E αS QS →
      (p * V ≤ c → StrictMonoOn (equilibriumPayoff π V c p E αS) (Icc 0 1)) ∧
      (c < p * V →
        StrictMonoOn (equilibriumPayoff π V c p E αS) (Ico 0 (sigmaBarOne E)) ∧
        StrictMonoOn (equilibriumPayoff π V c p E αS) (Ioc (sigmaBarTwo π V c p E) 1)) ∧
      (∀ σ ∈ Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ (equilibriumEffort E αS) σ →
        DifferentiableWithinAt ℝ (Function.uncurry π) (Icc 0 1 ×ˢ Ici 0)
          (σ, equilibriumEffort E αS σ) →
        (deriv (equilibriumPayoff π V c p E αS) σ < 0 ↔
          c < p * V ∧ sigmaBarOne E < σ ∧ σ < sigmaBarTwo π V c p E ∧
            conditionFiveLHS π (equilibriumEffort E αS) σ < 0))) ∧
    (∃ (V c g p : ℝ) (π : ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (αS QS : ℝ → ℝ),
      0 < c ∧ c < V ∧ 0 < g ∧ 0 < p ∧ p < 1 ∧ IsDetection π ∧ IsEffort π g E ∧
      IsEquilibriumFamily π V c p E αS QS ∧
      ∃ σ σ' : ℝ, sigmaBarOne E < σ ∧ σ < σ' ∧ σ' < sigmaBarTwo π V c p E ∧
        equilibriumPayoff π V c p E αS σ' < equilibriumPayoff π V c p E αS σ) := by
  constructor
  · intro V c g p π E αS QS hc hcV hg hp0 hp1 hπ hE hfam
    -- Part 1a: p * V ≤ c → StrictMonoOn on [0, 1]
    have h1a : p * V ≤ c → StrictMonoOn (equilibriumPayoff π V c p E αS) (Icc 0 1) := by
      intro hpV
      have hform : ∀ σ ∈ Icc (0 : ℝ) 1,
          equilibriumPayoff π V c p E αS σ = p * (V - c) * π σ 0 := by
        intro σ hσ
        rcases eq_or_lt_of_le hσ.2 with rfl | hσ_lt1
        · exact payoff_at_one hc hp1 hπ hfam
        · have heq := hfam σ hσ
          have hpf := payoff_formulas hc hcV hg hp0.le hp1.le hπ hE hσ heq
          have hno := no_obfuscation_equilibria hc hcV hg hp0.le hp1.le hπ hE ⟨hσ.1, hσ_lt1⟩
          rcases lt_or_eq_of_le hpV with hlt | heq_pV
          · have hα0 : αS σ = 0 := ((hno.1 hlt _ _ _).mp heq).2.1
            unfold equilibriumPayoff
            exact hpf.2.1 (by linarith)
          · have he0 : equilibriumEffort E αS σ = 0 := (hno.2.1 heq_pV _ _ _ heq).1
            rcases lt_or_eq_of_le heq.mem_alpha.2 with hαlt | hα1
            · unfold equilibriumPayoff
              exact hpf.2.1 hαlt
            · unfold equilibriumPayoff
              rw [hpf.2.2 hα1, he0, ← heq_pV]
              ring
      intro σ₁ hσ₁ σ₂ hσ₂ hlt
      rw [hform σ₁ hσ₁, hform σ₂ hσ₂]
      exact mul_lt_mul_of_pos_left (hπ.strictMono_zero σ₁ hσ₁ σ₂ hσ₂ hlt)
        (mul_pos hp0 (sub_pos.mpr hcV))
    -- Part 1b: c < p * V → StrictMonoOn on [0, σ̄1) and (σ̄2, 1]
    have h1b : c < p * V →
        StrictMonoOn (equilibriumPayoff π V c p E αS) (Ico 0 (sigmaBarOne E)) ∧
        StrictMonoOn (equilibriumPayoff π V c p E αS) (Ioc (sigmaBarTwo π V c p E) 1) := by
      intro hpV
      have hs1_le1 : sigmaBarOne E ≤ 1 := (sigmaBarOne_mem_Icc' E).2
      have hs2_nn : 0 ≤ sigmaBarTwo π V c p E := sigmaBarTwo_nonneg' π V c p E
      constructor
      · have hform1 : ∀ σ ∈ Ico (0 : ℝ) (sigmaBarOne E),
            equilibriumPayoff π V c p E αS σ = p * V - c + (1 - p) * π σ 0 * c := by
          intro σ hσ
          have hσ_lt1 : σ < 1 := hσ.2.trans_le hs1_le1
          have hσ_Icc : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ_lt1.le⟩
          have hE10 : E 1 σ = 0 := by
            have hne : {τ ∈ Icc (0 : ℝ) 1 | ∀ s ∈ Ico (0 : ℝ) τ, E 1 s = 0}.Nonempty :=
              ⟨0, ⟨le_rfl, zero_le_one⟩, fun _ hs => by linarith [hs.1, hs.2]⟩
            obtain ⟨τ, hτ, hστ⟩ := exists_lt_of_lt_csSup hne hσ.2
            exact hτ.2 σ ⟨hσ.1, hστ⟩
          have heq := hfam σ hσ_Icc
          have hno := (no_obfuscation_equilibria hc hcV hg hp0.le hp1.le hπ hE ⟨hσ.1, hσ_lt1⟩).2.2.2
            hpV hE10 _ _ _ |>.mp heq
          have hpf := payoff_formulas hc hcV hg hp0.le hp1.le hπ hE hσ_Icc heq
          unfold equilibriumPayoff
          rw [hpf.2.2 hno.2.1, hno.1]
        intro σ₁ hσ₁ σ₂ hσ₂ hlt
        have hσ₁_Icc : σ₁ ∈ Icc (0 : ℝ) 1 := ⟨hσ₁.1, (hσ₁.2.trans_le hs1_le1).le⟩
        have hσ₂_Icc : σ₂ ∈ Icc (0 : ℝ) 1 := ⟨hσ₂.1, (hσ₂.2.trans_le hs1_le1).le⟩
        rw [hform1 σ₁ hσ₁, hform1 σ₂ hσ₂]
        have hπlt := hπ.strictMono_zero σ₁ hσ₁_Icc σ₂ hσ₂_Icc hlt
        have hpos : 0 < (1 - p) * c := mul_pos (sub_pos.mpr hp1) hc
        nlinarith
      · have hform2 : ∀ σ ∈ Ioc (sigmaBarTwo π V c p E) 1,
            equilibriumPayoff π V c p E αS σ = p * (V - c) * π σ 0 := by
          intro σ hσ
          have hσ0 : 0 ≤ σ := hs2_nn.trans hσ.1.le
          have hσ_Icc : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ0, hσ.2⟩
          rcases eq_or_lt_of_le hσ.2 with rfl | hσ_lt1
          · exact payoff_at_one hc hp1 hπ hfam
          · have heq := hfam σ hσ_Icc
            have hobf := obfuscation_equilibria hc hcV hg hp1.le hπ hE hpV
            have hgap := hobf.2.1 σ hσ_Icc hσ.1
            have hQV : QS σ * V = c := (hobf.2.2.1 σ ⟨hσ0, hσ_lt1⟩ hgap _ _ _ heq).1
            have hS4 := (proposition_1 hc hcV hg hp0.le hp1.le hπ hE hσ_Icc heq).2.2 hQV
            unfold SolvesFour at hS4
            have hbrack : p * (1 - π σ 0) * (V - c) -
                (1 - p) * (1 - π σ (equilibriumEffort E αS σ)) * c = 0 := by
              change p * (1 - π σ 0) * (V - c) - (1 - p) * (1 - π σ (E (αS σ) σ)) * c = 0
              linarith
            unfold equilibriumPayoff sponsorPayoff
            rw [hbrack]; ring
        intro σ₁ hσ₁ σ₂ hσ₂ hlt
        have hσ₁_Icc : σ₁ ∈ Icc (0 : ℝ) 1 := ⟨hs2_nn.trans hσ₁.1.le, hσ₁.2⟩
        have hσ₂_Icc : σ₂ ∈ Icc (0 : ℝ) 1 := ⟨hs2_nn.trans hσ₂.1.le, hσ₂.2⟩
        rw [hform2 σ₁ hσ₁, hform2 σ₂ hσ₂]
        exact mul_lt_mul_of_pos_left (hπ.strictMono_zero σ₁ hσ₁_Icc σ₂ hσ₂_Icc hlt)
          (mul_pos hp0 (sub_pos.mpr hcV))
    refine ⟨h1a, h1b, ?_⟩
    -- Part 1c: derivative characterization on (0, 1)
    intro σ hσ heS_diff hπ_diff
    by_cases hpV : c < p * V
    · obtain ⟨hmono1, hmono2⟩ := h1b hpV
      by_cases hs1 : sigmaBarOne E < σ
      · by_cases hs2 : σ < sigmaBarTwo π V c p E
        · -- Interior region: σ ∈ (σ̄1, σ̄2)
          have hobf := obfuscation_equilibria hc hcV hg hp1.le hπ hE hpV
          have hpay_ev : ∀ᶠ s in nhds σ,
              equilibriumPayoff π V c p E αS s =
                p * V - c + (1 - p) * c * π s (equilibriumEffort E αS s) := by
            filter_upwards [Ioo_mem_nhds hσ.1 (lt_min hσ.2 hs2)] with s hs
            have hs_Icc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
            have hs_lt_s2 : s < sigmaBarTwo π V c p E := hs.2.trans_le (min_le_right _ _)
            have heq := hfam s hs_Icc
            have hα1 : αS s = 1 := ((hobf.1 s hs_Icc hs_lt_s2).1 _ _ _ heq).1
            have hpf := payoff_formulas hc hcV hg hp0.le hp1.le hπ hE hs_Icc heq
            unfold equilibriumPayoff
            rw [hpf.2.2 hα1]; ring
          have heS_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ equilibriumEffort E αS s := by
            intro s hs
            exact (hE (αS s) (hfam s hs).mem_alpha s hs).1
          have hdpi : HasDerivAt (fun s => π s (equilibriumEffort E αS s))
              (conditionFiveLHS π (equilibriumEffort E αS) σ) σ :=
            hasDerivAt_pi_comp hσ heS_nn heS_diff hπ_diff
          have hdu : HasDerivAt (fun s => p * V - c + (1 - p) * c * π s (equilibriumEffort E αS s))
              ((1 - p) * c * conditionFiveLHS π (equilibriumEffort E αS) σ) σ := by
            have h1 := (hdpi.const_mul ((1 - p) * c)).const_add (p * V - c)
            exact h1
          have hderiv_eq : deriv (equilibriumPayoff π V c p E αS) σ =
              (1 - p) * c * conditionFiveLHS π (equilibriumEffort E αS) σ := by
            rw [Filter.EventuallyEq.deriv_eq hpay_ev, hdu.deriv]
          rw [hderiv_eq]
          have hpos : 0 < (1 - p) * c := mul_pos (sub_pos.mpr hp1) hc
          constructor
          · intro hneg
            exact ⟨hpV, hs1, hs2, by nlinarith⟩
          · rintro ⟨_, _, _, h5⟩
            exact mul_neg_of_pos_of_neg hpos h5
        · -- σ ≥ σ̄2: monotone on (σ, 1) ⊆ (σ̄2, 1]
          push Not at hs2
          have hdn : 0 ≤ deriv (equilibriumPayoff π V c p E αS) σ :=
            deriv_nonneg_of_monotoneOn_Ioo_right hσ.2
              (hmono2.monotoneOn.mono (fun x hx => ⟨hs2.trans_lt hx.1, hx.2.le⟩))
          constructor
          · intro hneg; linarith
          · rintro ⟨_, _, hlt, _⟩; linarith
      · -- σ ≤ σ̄1: monotone on (0, σ) ⊆ [0, σ̄1)
        push Not at hs1
        have hdn : 0 ≤ deriv (equilibriumPayoff π V c p E αS) σ :=
          deriv_nonneg_of_monotoneOn_Ioo_left hσ.1
            (hmono1.monotoneOn.mono (fun x hx => ⟨hx.1.le, hx.2.trans_le hs1⟩))
        constructor
        · intro hneg; linarith
        · rintro ⟨_, hlt, _, _⟩; linarith
    · -- p * V ≤ c: monotone on (0, σ) ⊆ [0, 1]
      push Not at hpV
      have hdn : 0 ≤ deriv (equilibriumPayoff π V c p E αS) σ :=
        deriv_nonneg_of_monotoneOn_Ioo_left hσ.1
          ((h1a hpV).monotoneOn.mono (fun x hx => ⟨hx.1.le, hx.2.le.trans hσ.2.le⟩))
      constructor
      · intro hneg; linarith
      · rintro ⟨hlt, _, _, _⟩; linarith
  · -- Part 2: existence of backfire from M8 example_backfire
    obtain ⟨hdet, heff, hs1, hs2, hfam, _, hbf⟩ := example_backfire
    refine ⟨6, 1, 1, 1 / 2, examplePi, exampleEffort, exampleAlpha, exampleBelief,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      hdet, heff, hfam, 3 / 5, 4 / 5, ?_, by norm_num, ?_, hbf⟩
    · rw [hs1]; norm_num
    · rw [hs2]
      have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith
