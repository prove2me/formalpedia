-- Prove2me | solution 1 for StrategicObfuscation.obfuscation_equilibria
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-16T15:04:31.919657+00:00
-- url     : https://prove2.me/submissions/d3c5dab7-c216-48dd-bb04-05aae47335ac

import Mathlib
import Definitions.hex_db.hex_94.Def_StrategicObfuscation_IsDetection
import Definitions.hex_88.hex_f2.Def_StrategicObfuscation_IsEffort
import Definitions.hex_ec.hex_27.Def_StrategicObfuscation_IsEquilibrium
import Definitions.hex_95.hex_ef.Def_StrategicObfuscation_sigmaBarTwo
import Definitions.hex_09.hex_2a.Def_StrategicObfuscation_SolvesFour
import Theorems.hex_54.hex_05.Thm_StrategicObfuscation_effort_monotone
import Theorems.hex_11.hex_68.Thm_StrategicObfuscation_posterior_le_prior
import Theorems.hex_83.hex_98.Thm_StrategicObfuscation_proposition_1
import Theorems.hex_8e.hex_bd.Thm_StrategicObfuscation_claim_threshold

open Set StrategicObfuscation

theorem solution {V c g p : ℝ} {π : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ}
    (hc : 0 < c) (hcV : c < V) (hg : 0 < g) (hp1 : p ≤ 1)
    (hπ : IsDetection π) (hE : IsEffort π g E) (hpV : c < p * V) :
    (∀ σ ∈ Icc (0 : ℝ) 1, σ < sigmaBarTwo π V c p E →
      (∀ e α Q, IsEquilibrium π V c p E σ e α Q → α = 1 ∧ e = E 1 σ ∧ c < Q * V) ∧
      ∃ Q, IsEquilibrium π V c p E σ (E 1 σ) 1 Q) ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, sigmaBarTwo π V c p E < σ → gap π V c p E σ ≤ 0) ∧
    (∀ σ ∈ Ico (0 : ℝ) 1, gap π V c p E σ ≤ 0 →
      ∀ e α Q, IsEquilibrium π V c p E σ e α Q → Q * V = c ∧ 0 < α) ∧
    (∀ σ ∈ Ico (0 : ℝ) 1, gap π V c p E σ ≤ 0 →
      ContinuousOn (fun α => E α σ) (Icc 0 1) → ContinuousOn (π σ) (Ici 0) →
      ∃ α ∈ Icc (0 : ℝ) 1, SolvesFour π V c p E σ α ∧
        IsEquilibrium π V c p E σ (E α σ) α (c / V)) ∧
    (∀ σ ∈ Icc (0 : ℝ) 1, gap π V c p E σ = 0 → SolvesFour π V c p E σ 1) ∧
    SolvesFour π V c p E 1 0 := by
  have hV : 0 < V := hc.trans hcV
  have hp0 : 0 < p := by nlinarith
  have hmon_eff := effort_monotone hg hπ hE
  have hanti_gap : StrictAntiOn (gap π V c p E) (Icc 0 1) :=
    (claim_threshold hc hcV hg hp1 hπ hE hpV).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: σ < σ̄2
    intro σ hσ hlt
    have hne : {τ ∈ Icc (0 : ℝ) 1 | 0 < gap π V c p E τ}.Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hs2 : sigmaBarTwo π V c p E = 0 := by
        unfold sigmaBarTwo; rw [hempty, Real.sSup_empty]
      linarith [hσ.1]
    obtain ⟨τ, hτ, hστ⟩ := exists_lt_of_lt_csSup hne hlt
    have hσ_lt1 : σ < 1 := hστ.trans_le hτ.1.2
    have hgap_pos : 0 < gap π V c p E σ := hτ.2.trans (hanti_gap hσ hτ.1 hστ)
    have hπσ0_lt : π σ 0 < 1 := by
      rw [← hπ.one_zero]
      exact hπ.strictMono_zero σ hσ 1 ⟨zero_le_one, le_rfl⟩ hσ_lt1
    constructor
    · intro e α Q heq
      have he_le : e ≤ E 1 σ := by
        rw [heq.effort]
        rcases eq_or_lt_of_le heq.mem_alpha.2 with hα1 | hαlt
        · rw [hα1]
        · exact hmon_eff.2.2.1 α heq.mem_alpha 1 ⟨zero_le_one, le_rfl⟩ hαlt σ hσ
      have he0 : 0 ≤ e := by rw [heq.effort]; exact (hE α heq.mem_alpha σ hσ).1
      have hπ_le : π σ (E 1 σ) ≤ π σ e := hπ.anti_effort σ hσ e (E 1 σ) he0 he_le
      have h3 : (1 - p) * c * (1 - π σ e) < p * (V - c) * (1 - π σ 0) := by
        have hmul : (1 - p) * c * (1 - π σ e) ≤ (1 - p) * c * (1 - π σ (E 1 σ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sub_nonneg.mpr hp1) hc.le)
        unfold gap at hgap_pos
        linarith
      have hQV : c < Q * V :=
        (posterior_le_prior hc hcV hg hp0.le hp1 hπ hE ⟨hσ.1, hσ_lt1⟩ heq).2.mpr h3
      have hp1_res := (proposition_1 hc hcV hg hp0.le hp1 hπ hE hσ heq).1 hQV
      exact ⟨hp1_res.1, hp1_res.2, hQV⟩
    · set A := (1 - π σ 0) * p
      set B := (1 - π σ (E 1 σ)) * (1 - p)
      have hA_pos : 0 < A := mul_pos (sub_pos.mpr hπσ0_lt) hp0
      have hB_nn : 0 ≤ B :=
        mul_nonneg (sub_nonneg.mpr (hπ.mem_Icc σ hσ (E 1 σ) (hE 1 ⟨zero_le_one, le_rfl⟩ σ hσ).1).2)
          (sub_nonneg.mpr hp1)
      have hD_pos : 0 < A + B := by linarith
      refine ⟨A / (A + B), rfl, ⟨zero_le_one, le_rfl⟩,
        ⟨div_nonneg hA_pos.le hD_pos.le, (div_le_one hD_pos).mpr (by linarith)⟩, ?_, ?_⟩
      · exact div_mul_cancel₀ A hD_pos.ne'
      · intro a ha
        have hQV_gt : c < A / (A + B) * V := by
          rw [div_mul_eq_mul_div, lt_div_iff₀ hD_pos]
          unfold gap at hgap_pos
          dsimp only [A, B]
          linarith
        nlinarith [ha.2]
  · -- Part 2: σ > σ̄2 → gap σ ≤ 0
    intro σ hσ hgt
    by_contra hpos
    push Not at hpos
    have hbdd : BddAbove {τ ∈ Icc (0 : ℝ) 1 | 0 < gap π V c p E τ} :=
      ⟨1, fun _ hx => hx.1.2⟩
    have hle : σ ≤ sigmaBarTwo π V c p E := le_csSup hbdd ⟨hσ, hpos⟩
    linarith
  · -- Part 3: σ ∈ [0, 1), gap σ ≤ 0 → Q * V = c ∧ 0 < α
    intro σ hσ hgap e α Q heq
    have hσ_Icc : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.le⟩
    have hπσ0_lt : π σ 0 < 1 := by
      rw [← hπ.one_zero]
      exact hπ.strictMono_zero σ hσ_Icc 1 ⟨zero_le_one, le_rfl⟩ hσ.2
    have hprop1 := proposition_1 hc hcV hg hp0.le hp1 hπ hE hσ_Icc heq
    have hpost := posterior_le_prior hc hcV hg hp0.le hp1 hπ hE hσ heq
    have hQ_eq_p_of_e0 : e = 0 → Q = p := by
      intro he0
      have hb := heq.bayes
      rw [he0] at hb
      have h1 : (1 - π σ 0) * p + (1 - π σ 0) * (1 - p) = 1 - π σ 0 := by ring
      rw [h1] at hb
      have hne : 1 - π σ 0 ≠ 0 := by linarith
      exact mul_right_cancel₀ hne (by linarith)
    have hQV_eq : Q * V = c := by
      rcases lt_trichotomy (Q * V) c with hlt | heq' | hgt
      · have he0 : e = 0 := (hprop1.2.1 hlt).2
        have hQp : Q = p := hQ_eq_p_of_e0 he0
        rw [hQp] at hlt
        linarith
      · exact heq'
      · have he1 : e = E 1 σ := (hprop1.1 hgt).2
        have h3 := hpost.2.mp hgt
        rw [he1] at h3
        unfold gap at hgap
        linarith
    have hα_pos : 0 < α := by
      refine lt_of_le_of_ne heq.mem_alpha.1 ?_
      intro h0
      have he0 : e = 0 := by
        rw [heq.effort, ← h0]
        exact hmon_eff.1 σ hσ_Icc
      have hQp : Q = p := hQ_eq_p_of_e0 he0
      rw [hQp] at hQV_eq
      linarith
    exact ⟨hQV_eq, hα_pos⟩
  · -- Part 4: IVT existence of α solving (4) and giving an equilibrium
    intro σ hσ hgap hEc hπc
    have hσ_Icc : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.le⟩
    have hπσ0_lt : π σ 0 < 1 := by
      rw [← hπ.one_zero]
      exact hπ.strictMono_zero σ hσ_Icc 1 ⟨zero_le_one, le_rfl⟩ hσ.2
    let F : ℝ → ℝ := fun α =>
      (1 - π σ 0) * p * (V - c) - (1 - π σ (E α σ)) * (1 - p) * c
    have hFc : ContinuousOn F (Icc 0 1) := by
      have hπE : ContinuousOn (fun α => π σ (E α σ)) (Icc 0 1) :=
        hπc.comp hEc (fun α hα => (hE α hα σ hσ_Icc).1)
      exact continuousOn_const.sub
        (((continuousOn_const.sub hπE).mul continuousOn_const).mul continuousOn_const)
    have hF0 : 0 < F 0 := by
      dsimp only [F]
      rw [hmon_eff.1 σ hσ_Icc]
      have : (1 - π σ 0) * p * (V - c) - (1 - π σ 0) * (1 - p) * c =
          (1 - π σ 0) * (p * V - c) := by ring
      rw [this]
      exact mul_pos (sub_pos.mpr hπσ0_lt) (sub_pos.mpr hpV)
    have hF1 : F 1 ≤ 0 := hgap
    have hmem : (0 : ℝ) ∈ F '' Icc (0 : ℝ) 1 :=
      intermediate_value_Icc' zero_le_one hFc ⟨hF1, hF0.le⟩
    obtain ⟨α, hα_Icc, hFα⟩ := hmem
    have hS4 : SolvesFour π V c p E σ α := by
      unfold SolvesFour
      dsimp only [F] at hFα
      linarith
    refine ⟨α, hα_Icc, hS4, rfl, hα_Icc,
      ⟨div_nonneg hc.le hV.le, (div_le_one hV).mpr hcV.le⟩, ?_, ?_⟩
    · unfold SolvesFour at hS4
      have hmul : (c / V) * ((1 - π σ 0) * p + (1 - π σ (E α σ)) * (1 - p)) * V =
          (1 - π σ 0) * p * V := by
        have : (c / V) * ((1 - π σ 0) * p + (1 - π σ (E α σ)) * (1 - p)) * V =
            c * ((1 - π σ 0) * p + (1 - π σ (E α σ)) * (1 - p)) := by
          field_simp [hV.ne']
        rw [this, hS4]; ring
      exact mul_right_cancel₀ hV.ne' hmul
    · intro a _
      have h0 : c / V * V - c = 0 := by field_simp [hV.ne']; ring
      rw [h0]; simp
  · -- Part 5: gap σ = 0 → SolvesFour σ 1
    intro σ _ hgap0
    unfold gap at hgap0
    unfold SolvesFour
    linarith
  · -- Part 6: SolvesFour 1 0
    unfold SolvesFour
    rw [hmon_eff.1 1 ⟨zero_le_one, le_rfl⟩, hπ.one_zero]
    ring
