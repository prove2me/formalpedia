-- Prove2me | solution 1 for SharedControl.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T20:50:35.992484+00:00
-- url     : https://prove2.me/submissions/f616f780-0378-4172-9ec6-75cc82fe367b

import Mathlib
import Definitions.hex_8a.hex_df.Def_SharedControl_Model
import Definitions.hex_b6.hex_27.Def_SharedControl_Standing
import Definitions.hex_f9.hex_3d.Def_SharedControl_Feasible
import Definitions.hex_a3.hex_41.Def_SharedControl_ts
import Definitions.hex_cc.hex_18.Def_SharedControl_rbar
import Definitions.hex_c6.hex_6e.Def_SharedControl_Ps
import Definitions.hex_d2.hex_73.Def_SharedControl_S
import Definitions.hex_4a.hex_71.Def_SharedControl_Utilde
import Theorems.hex_e5.hex_9a.Thm_SharedControl_proposition_1

open MeasureTheory SharedControl

private lemma Ps_le_one {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M) :
    Ps M ≤ 1 := by
  have := hM.isProbabilityMeasure
  rw [Ps, Measure.real_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

private lemma S_sub_S {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (z₁ z₂ : ℝ) :
    S M z₂ - S M z₁ = M.q * (1 - Ps M) * (2 * M.πg) * (z₂ - z₁) := by
  unfold S
  ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (hM : Standing M) :
    MonotoneOn (S M) (Set.Icc 0 1) ∧
      (StrictMonoOn (S M) (Set.Icc 0 1) ↔ (0 < M.q ∧ 2 * M.πg < rbar M - M.rl)) ∧
      (∀ z z' : ℝ, Utilde M z = Utilde M z') ∧
      AntitoneOn (fun z => Utilde M z - S M z) (Set.Icc 0 1) := by
  have hPs_le : Ps M ≤ 1 := Ps_le_one M hM
  have hslope_nonneg : 0 ≤ M.q * (1 - Ps M) * (2 * M.πg) := by
    have h1 : 0 ≤ 1 - Ps M := sub_nonneg.mpr hPs_le
    have h2 : 0 ≤ 2 * M.πg := by linarith [hM.πg_pos]
    exact mul_nonneg (mul_nonneg hM.q_nonneg h1) h2
  have hmono : MonotoneOn (S M) (Set.Icc 0 1) := by
    intro z₁ _ z₂ _ hle
    have hdiff : 0 ≤ S M z₂ - S M z₁ := by
      rw [S_sub_S]
      exact mul_nonneg hslope_nonneg (sub_nonneg.mpr hle)
    linarith
  have hstrict : StrictMonoOn (S M) (Set.Icc 0 1) ↔ (0 < M.q ∧ 2 * M.πg < rbar M - M.rl) := by
    have hprop1 : Ps M = 1 ↔ rbar M - M.rl ≤ 2 * M.πg := (proposition_1 M hM).2
    have hPs_lt_iff : Ps M < 1 ↔ 2 * M.πg < rbar M - M.rl := by
      constructor
      · intro hlt
        by_contra hle
        push Not at hle
        have heq : Ps M = 1 := hprop1.mpr hle
        linarith
      · intro hgt
        refine lt_of_le_of_ne hPs_le ?_
        intro heq
        have hle := hprop1.mp heq
        linarith
    constructor
    · intro hsm
      have h01 : S M 0 < S M 1 := hsm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
      have hslope_pos : 0 < M.q * (1 - Ps M) * (2 * M.πg) := by
        have h := S_sub_S M 0 1
        linarith
      have h2πg_pos : 0 < 2 * M.πg := by linarith [hM.πg_pos]
      have hq1_pos : 0 < M.q * (1 - Ps M) := (mul_pos_iff_of_pos_right h2πg_pos).mp hslope_pos
      have hq_pos : 0 < M.q := by
        rcases eq_or_lt_of_le hM.q_nonneg with hq0 | hqpos
        · exfalso; rw [← hq0, zero_mul] at hq1_pos; exact lt_irrefl 0 hq1_pos
        · exact hqpos
      have h1_pos : 0 < 1 - Ps M := (mul_pos_iff_of_pos_left hq_pos).mp hq1_pos
      exact ⟨hq_pos, hPs_lt_iff.mp (by linarith)⟩
    · intro ⟨hq_pos, hparam⟩
      have hPs_lt : Ps M < 1 := hPs_lt_iff.mpr hparam
      have hslope_pos : 0 < M.q * (1 - Ps M) * (2 * M.πg) :=
        mul_pos (mul_pos hq_pos (sub_pos.mpr hPs_lt)) (by linarith [hM.πg_pos])
      intro z₁ _ z₂ _ hlt
      have hdiff : 0 < S M z₂ - S M z₁ := by
        rw [S_sub_S]
        exact mul_pos hslope_pos (sub_pos.mpr hlt)
      linarith
  have hUtilde : ∀ z z' : ℝ, Utilde M z = Utilde M z' := fun _ _ => rfl
  have hanti : AntitoneOn (fun z => Utilde M z - S M z) (Set.Icc 0 1) := by
    intro z₁ hz₁ z₂ hz₂ hle
    have hS := hmono hz₁ hz₂ hle
    have hU := hUtilde z₁ z₂
    linarith
  exact ⟨hmono, hstrict, hUtilde, hanti⟩
