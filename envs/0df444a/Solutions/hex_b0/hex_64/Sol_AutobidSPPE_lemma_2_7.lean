-- Prove2me | solution 1 for AutobidSPPE.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:18:40.071989+00:00
-- url     : https://prove2.me/submissions/8faf3eb1-954c-48d2-84f7-6012e14b59a9

import Mathlib
import Definitions.hex_bb.hex_07.Def_AutobidSPPE_Lib_Ind
open AutobidSPPE

namespace AutobidSPPE.B2

theorem upd_nonneg {n : ℕ} (y : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (i : Fin n) (a : ℝ) (ha : 0 ≤ a) :
    ∀ j, 0 ≤ Function.update y i a j := by
  intro j
  rcases eq_or_ne j i with h | h
  · simp [h, ha]
  · rw [Function.update_of_ne h]; exact hy j

theorem upd_norm {n : ℕ} (y w : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    ‖Function.update y i a - Function.update w i a‖ ≤ ‖y - w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rcases eq_or_ne j i with h | h
  · simp [h]
  · simp only [Pi.sub_apply, Function.update_of_ne h]
    exact norm_le_pi_norm (y - w) j

theorem F_close {n : ℕ} (y w : Fin n → ℝ) (hy : ∀ j, 0 ≤ y j) (hw : ∀ j, 0 ≤ w j) (i : Fin n)
    (a : ℝ) (ha : 0 ≤ a) :
    |endpointSpend (Function.update y i a) i - endpointSpend (Function.update w i a) i| ≤
      2 * ‖y - w‖ :=
  le_trans (ES_lip2 _ _ (upd_nonneg y hy i a ha) (upd_nonneg w hw i a ha) i)
    (mul_le_mul_of_nonneg_left (upd_norm y w i a) (by norm_num))

theorem EB_upper {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (i : Fin n) (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → ‖y - w‖ < δ →
      endpointResponse vbar ρ y i < endpointResponse vbar ρ w i + ε := by
  obtain ⟨hfl, hle, hfeas, -, hmax, hgt⟩ := EB_spec vbar ρ hvbar hρ w hw i
  have hb0 : 0 < endpointResponse vbar ρ w i :=
    lt_of_lt_of_le (lt_min (hvbar i) (by linarith [hρ i])) hfl
  by_cases hc : endpointResponse vbar ρ w i + ε ≤ vbar i
  · have h1 := hgt _ (by linarith) hc
    refine ⟨(endpointSpend (Function.update w i (endpointResponse vbar ρ w i + ε)) i - ρ i) / 2,
      by linarith, fun y hy hyw => ?_⟩
    have hcl := F_close y w hy hw i (endpointResponse vbar ρ w i + ε) (by linarith)
    have hlt : ρ i < endpointSpend (Function.update y i (endpointResponse vbar ρ w i + ε)) i := by
      have := (abs_sub_lt_iff.1 (lt_of_le_of_lt hcl (show 2 * ‖y - w‖ <
        endpointSpend (Function.update w i (endpointResponse vbar ρ w i + ε)) i - ρ i by linarith))).2
      linarith
    by_contra hcon
    push Not at hcon
    obtain ⟨-, -, hfy, -⟩ := EB_spec vbar ρ hvbar hρ y hy i
    have hm := (ES_own_upper y hy i _ _ (by linarith) hcon).1
    linarith
  · refine ⟨1, one_pos, fun y hy _ => ?_⟩
    have := (EB_spec vbar ρ hvbar hρ y hy i).2.1
    push Not at hc
    linarith

theorem EB_lower {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (i : Fin n) (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y : Fin n → ℝ, (∀ j, 0 ≤ y j) → ‖y - w‖ < δ →
      endpointResponse vbar ρ w i - ε < endpointResponse vbar ρ y i := by
  obtain ⟨hfl, hle, hfeas, -, hmax, hgt⟩ := EB_spec vbar ρ hvbar hρ w hw i
  set b := endpointResponse vbar ρ w i with hbdef
  set a := b - ε / 2 with hadef
  by_cases ha : a < 0
  · refine ⟨1, one_pos, fun y hy _ => ?_⟩
    have h1 := (EB_spec vbar ρ hvbar hρ y hy i).1
    have h2 : 0 < min (vbar i) (4 * ρ i) := lt_min (hvbar i) (by linarith [hρ i])
    linarith
  push Not at ha
  have hFa0 := ES_nonneg_le (Function.update w i a) (upd_nonneg w hw i a ha) i
  simp only [Function.update_self] at hFa0
  have hFa : endpointSpend (Function.update w i a) i < ρ i := by
    rcases eq_or_lt_of_le hFa0.1 with h0 | hpos
    · rw [← h0]; exact hρ i
    · have hapos : 0 < a := by linarith [hFa0.2]
      have hlow := ES_own_lower w hw i a b hapos (by linarith)
      by_contra hcon
      push Not at hcon
      have hab : 0 ≤ a * b := by nlinarith
      have h3 : a * b * (endpointSpend (Function.update w i b) i -
          endpointSpend (Function.update w i a) i) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hab (by linarith)
      have h4 : 0 < (b - a) * endpointSpend (Function.update w i a) i ^ 2 :=
        mul_pos (by linarith) (pow_pos hpos 2)
      linarith
  refine ⟨(ρ i - endpointSpend (Function.update w i a) i) / 2, by linarith, fun y hy hyw => ?_⟩
  have hcl := F_close y w hy hw i a ha
  have hlt : endpointSpend (Function.update y i a) i ≤ ρ i := by
    have := (abs_sub_lt_iff.1 (lt_of_le_of_lt hcl (show 2 * ‖y - w‖ <
      ρ i - endpointSpend (Function.update w i a) i by linarith))).1
    linarith
  have := (EB_spec vbar ρ hvbar hρ y hy i).2.2.2.2.1 a ha (by linarith) hlt
  linarith

theorem EB_cont {n : ℕ} (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i)
    (i : Fin n) : ContinuousOn (fun y => endpointResponse vbar ρ y i) (Set.Icc 0 vbar) := by
  intro w hw
  have h0 : ∀ y ∈ Set.Icc (0 : Fin n → ℝ) vbar, ∀ j, 0 ≤ y j :=
    fun y hy j => by have := (Pi.le_def.1 hy.1) j; simpa using this
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := EB_upper vbar ρ hvbar hρ i w (h0 w hw) ε hε
  obtain ⟨δ2, hδ2, h2⟩ := EB_lower vbar ρ hvbar hρ i w (h0 w hw) ε hε
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun {y} hy hyw => ?_⟩
  rw [dist_eq_norm] at hyw
  rw [Real.dist_eq, abs_sub_lt_iff]
  have a1 := h1 y (h0 y hy) (lt_of_lt_of_le hyw (min_le_left _ _))
  have a2 := h2 y (h0 y hy) (lt_of_lt_of_le hyw (min_le_right _ _))
  constructor <;> linarith

end AutobidSPPE.B2

theorem solution {n : ℕ} (hn : 2 ≤ n) (vbar ρ : Fin n → ℝ) (hvbar : ∀ i, 0 < vbar i) (hρ : ∀ i, 0 < ρ i) :
    (∀ i, ContinuousOn (fun y => endpointResponse vbar ρ y i) (Set.Icc 0 vbar)) ∧
    (∀ y ∈ Set.Icc 0 vbar, ∀ i, min (vbar i) (4 * ρ i) ≤ endpointResponse vbar ρ y i) ∧
    (∀ i, min (vbar i) (4 * ρ i) = 2 * endpointFloor vbar ρ i) ∧
    (∃ y ∈ Set.Icc 0 vbar, ∀ i, endpointResponse vbar ρ y i = y i) ∧
    (∀ y ∈ Set.Icc 0 vbar, (∀ i, endpointResponse vbar ρ y i = y i) ↔
      ∀ i, 0 < y i ∧ y i ≤ vbar i ∧ endpointSpend y i ≤ ρ i ∧
        (y i < vbar i → endpointSpend y i = ρ i)) ∧
    (∀ τ : Fin n → ℝ, (∀ i, 0 < τ i ∧ τ i ≤ 1) → ∀ y ∈ endpointBox vbar ρ,
      (fun i => (1 - τ i) * y i + τ i * endpointResponse vbar ρ y i) ∈ endpointBox vbar ρ) ∧
    (∀ τ : Fin n → ℝ, (∀ i, 0 < τ i ∧ τ i ≤ 1) → ∀ y0 ∈ Set.Icc 0 vbar, ∀ t : ℕ, T0 τ ≤ t →
      endpointIterate vbar ρ τ y0 t ∈ endpointBox vbar ρ) := by
  have hv0 : ∀ y ∈ Set.Icc (0 : Fin n → ℝ) vbar, ∀ j, 0 ≤ y j :=
    fun y hy j => by have := (Pi.le_def.1 hy.1) j; simpa using this
  have hvv : ∀ y ∈ Set.Icc (0 : Fin n → ℝ) vbar, ∀ j, y j ≤ vbar j :=
    fun y hy j => (Pi.le_def.1 hy.2) j
  refine ⟨fun i => B2.EB_cont vbar ρ hvbar hρ i, fun y hy i => (EB_spec vbar ρ hvbar hρ y (hv0 y hy) i).1,
    fun i => ?_, ?_, fun y hy => ?_, fun τ hτ y hy => box_invariant vbar ρ hvbar hρ τ hτ y hy,
    fun τ hτ y0 hy0 t ht => box_entry (by omega) vbar ρ hvbar hρ τ hτ y0
      (fun i => ⟨hv0 y0 hy0 i, hvv y0 hy0 i⟩) t ht⟩
  · unfold endpointFloor
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    congr 1 <;> ring
  · obtain ⟨z, ⟨hz, -⟩, -⟩ := condEq_EU hn vbar vbar ρ (fun i => ⟨hvbar i, le_rfl⟩) hρ n le_rfl 0
      (fun j hj => absurd j.isLt (by omega))
    refine ⟨z, ⟨Pi.le_def.2 fun j => ?_, Pi.le_def.2 fun j => ?_⟩, fun i => (hz.2 i i.isLt).symm⟩
    · simpa using (box_pos vbar ρ hvbar hρ z hz.1 j).2.1.le
    · exact (box_pos vbar ρ hvbar hρ z hz.1 j).2.2.1
  · constructor
    · intro h i
      have := (EB_fixed_iff vbar ρ hvbar hρ y (hv0 y hy) i (hvv y hy i)).1 (h i)
      exact ⟨this.1, hvv y hy i, this.2⟩
    · intro h i
      exact (EB_fixed_iff vbar ρ hvbar hρ y (hv0 y hy) i (hvv y hy i)).2 ⟨(h i).1, (h i).2.2⟩
