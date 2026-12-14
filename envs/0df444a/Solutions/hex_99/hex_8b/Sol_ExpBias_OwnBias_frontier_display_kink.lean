-- Prove2me | solution 1 for ExpBias.OwnBias.frontier_display_kink
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:48:34.047005+00:00
-- url     : https://prove2.me/submissions/46ddfdfb-53a8-4959-b777-d0b06bc1c442

import Mathlib
import Definitions.hex_98.hex_b8.Def_ExpBias_OwnBias_Model

/-!
# The display `V` of the rule "exploit iff `w`" and its maximisers at the kinks of `E`

Write `a = p (vW - vS)` and `b = (1 - p) (vS - vN)`; both are positive under the standing
assumptions. The display `V` is affine in `(λw, λn)` with slopes `a` and `b`, and `p̂ < p` is
the same as `b < a`. The proof writes the gap between the value at a kink of the frontier and
the value at an arbitrary experiment as a combination, with nonnegative coefficients, of the
slacks of two constraints of `E`:

* `V(1, λ) - V(e) = (a - b) (1 - λw) + b (Λ - (λw + λn))`,
* `V(λ, 1) - V(e) = (b - a) (1 - λn) + a (Λ - (λw + λn))`.

Both slacks vanish only at the kink itself.
-/

open ExpBias.OwnBias

/-- The display `V`: the four state-signal terms of the expected payoff of the rule
"exploit after `w`, status quo after `n`". -/
private theorem ruleValue_id_eq (P : Params) (e : Experiment) :
    ruleValue P e id =
      P.p * e.lw * P.vW + (1 - P.p) * (1 - e.ln) * P.vN +
        ((1 - P.p) * e.ln + P.p * (1 - e.lw)) * P.vS := by
  -- state `W`, signal `w`: exploit, payoff `vW`
  have hWw : joint P e true true * payoff P true (id true) = P.p * e.lw * P.vW := by
    simp only [joint, payoff, id, if_true]
  -- state `W`, signal `n`: status quo, payoff `vS`
  have hWn : joint P e true false * payoff P true (id false) = P.p * (1 - e.lw) * P.vS := by
    simp only [joint, payoff, id, if_true, Bool.false_eq_true, if_false]
  -- state `N`, signal `w`: exploit, payoff `vN`
  have hNw : joint P e false true * payoff P false (id true) =
      (1 - P.p) * (1 - e.ln) * P.vN := by
    simp only [joint, payoff, id, if_true, Bool.false_eq_true, if_false]
  -- state `N`, signal `n`: status quo, payoff `vS`
  have hNn : joint P e false false * payoff P false (id false) =
      (1 - P.p) * e.ln * P.vS := by
    simp only [joint, payoff, id, Bool.false_eq_true, if_false]
  unfold ruleValue
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, hWw, hWn, hNw, hNn]
  ring

/-- `p̂ < p` says that the slope `a = p (vW - vS)` of `V` in `λw` exceeds its slope
`b = (1 - p) (vS - vN)` in `λn`. -/
private theorem slope_lt_of_pHat_lt (P : Params) (hP : P.Standing) (h : pHat P < P.p) :
    (1 - P.p) * (P.vS - P.vN) < P.p * (P.vW - P.vS) := by
  have hd : 0 < P.vW - P.vN := by
    have h1 := hP.vN_lt_vS
    have h2 := hP.vS_lt_vW
    linarith
  have h' : P.vS - P.vN < P.p * (P.vW - P.vN) := by
    unfold pHat at h
    exact (div_lt_iff₀ hd).mp h
  linarith

/-- `p < p̂` says that the slope `b = (1 - p) (vS - vN)` of `V` in `λn` exceeds its slope
`a = p (vW - vS)` in `λw`. -/
private theorem slope_lt_of_lt_pHat (P : Params) (hP : P.Standing) (h : P.p < pHat P) :
    P.p * (P.vW - P.vS) < (1 - P.p) * (P.vS - P.vN) := by
  have hd : 0 < P.vW - P.vN := by
    have h1 := hP.vN_lt_vS
    have h2 := hP.vS_lt_vW
    linarith
  have h' : P.p * (P.vW - P.vN) < P.vS - P.vN := by
    unfold pHat at h
    exact (lt_div_iff₀ hd).mp h
  linarith

/-- The gap to the w-biased kink `A = {1, λ}`, written with the slacks of `λw ≤ 1` and
`λw + λn ≤ Λ`. -/
private theorem gap_wBiased (P : Params) (e : Experiment) :
    ruleValue P (wBiased P) id - ruleValue P e id =
      (P.p * (P.vW - P.vS) - (1 - P.p) * (P.vS - P.vN)) * (1 - e.lw) +
        (1 - P.p) * (P.vS - P.vN) * (P.Lam - (e.lw + e.ln)) := by
  rw [ruleValue_id_eq, ruleValue_id_eq]
  simp only [wBiased, lam]
  ring

/-- The gap to the n-biased kink `B = {λ, 1}`, written with the slacks of `λn ≤ 1` and
`λw + λn ≤ Λ`. -/
private theorem gap_nBiased (P : Params) (e : Experiment) :
    ruleValue P (nBiased P) id - ruleValue P e id =
      ((1 - P.p) * (P.vS - P.vN) - P.p * (P.vW - P.vS)) * (1 - e.ln) +
        P.p * (P.vW - P.vS) * (P.Lam - (e.lw + e.ln)) := by
  rw [ruleValue_id_eq, ruleValue_id_eq]
  simp only [nBiased, lam]
  ring

theorem solution (P : Params) (hP : P.Standing) :
    (∀ e : Experiment, ruleValue P e id =
        P.p * e.lw * P.vW + (1 - P.p) * (1 - e.ln) * P.vN +
          ((1 - P.p) * e.ln + P.p * (1 - e.lw)) * P.vS) ∧
    (pHat P < P.p → ∀ e : Experiment, InE P e → e ≠ wBiased P →
        ruleValue P e id < ruleValue P (wBiased P) id) ∧
    (P.p < pHat P → ∀ e : Experiment, InE P e → e ≠ nBiased P →
        ruleValue P e id < ruleValue P (nBiased P) id) := by
  -- the two slopes of `V` are positive
  have ha : 0 < P.p * (P.vW - P.vS) :=
    mul_pos hP.p_pos (sub_pos.mpr hP.vS_lt_vW)
  have hb : 0 < (1 - P.p) * (P.vS - P.vN) :=
    mul_pos (sub_pos.mpr hP.p_lt_one) (sub_pos.mpr hP.vN_lt_vS)
  constructor
  · -- the display
    exact ruleValue_id_eq P
  constructor
  · -- `p̂ < p`: the kink `A = {1, λ}`
    intro hp e he hne
    obtain ⟨-, hlw1, -, -, -, hsum⟩ := he
    have hab := slope_lt_of_pHat_lt P hP hp
    have key := gap_wBiased P e
    have h1 : 0 ≤ (P.p * (P.vW - P.vS) - (1 - P.p) * (P.vS - P.vN)) * (1 - e.lw) :=
      mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hlw1)
    have h2 : 0 ≤ (1 - P.p) * (P.vS - P.vN) * (P.Lam - (e.lw + e.ln)) :=
      mul_nonneg hb.le (sub_nonneg.mpr hsum)
    rcases lt_or_eq_of_le hlw1 with hlt | heq
    · -- `λw < 1`: the first term of the gap is positive
      have h1' : 0 < (P.p * (P.vW - P.vS) - (1 - P.p) * (P.vS - P.vN)) * (1 - e.lw) :=
        mul_pos (sub_pos.mpr hab) (sub_pos.mpr hlt)
      linarith
    · -- `λw = 1`: then `λn ≠ Λ - 1`, so `λw + λn < Λ` and the second term is positive
      have hln : e.ln ≠ P.Lam - 1 := by
        intro hln
        apply hne
        cases e
        simp only [wBiased, lam, Experiment.mk.injEq]
        exact ⟨heq, hln⟩
      have hlt : e.lw + e.ln < P.Lam := by
        rcases lt_or_eq_of_le hsum with h | h
        · exact h
        · exact absurd (by linarith) hln
      have h2' : 0 < (1 - P.p) * (P.vS - P.vN) * (P.Lam - (e.lw + e.ln)) :=
        mul_pos hb (sub_pos.mpr hlt)
      linarith
  · -- `p < p̂`: the kink `B = {λ, 1}`
    intro hp e he hne
    obtain ⟨-, -, -, hln1, -, hsum⟩ := he
    have hab := slope_lt_of_lt_pHat P hP hp
    have key := gap_nBiased P e
    have h1 : 0 ≤ ((1 - P.p) * (P.vS - P.vN) - P.p * (P.vW - P.vS)) * (1 - e.ln) :=
      mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hln1)
    have h2 : 0 ≤ P.p * (P.vW - P.vS) * (P.Lam - (e.lw + e.ln)) :=
      mul_nonneg ha.le (sub_nonneg.mpr hsum)
    rcases lt_or_eq_of_le hln1 with hlt | heq
    · -- `λn < 1`: the first term of the gap is positive
      have h1' : 0 < ((1 - P.p) * (P.vS - P.vN) - P.p * (P.vW - P.vS)) * (1 - e.ln) :=
        mul_pos (sub_pos.mpr hab) (sub_pos.mpr hlt)
      linarith
    · -- `λn = 1`: then `λw ≠ Λ - 1`, so `λw + λn < Λ` and the second term is positive
      have hlw : e.lw ≠ P.Lam - 1 := by
        intro hlw
        apply hne
        cases e
        simp only [nBiased, lam, Experiment.mk.injEq]
        exact ⟨hlw, heq⟩
      have hlt : e.lw + e.ln < P.Lam := by
        rcases lt_or_eq_of_le hsum with h | h
        · exact h
        · exact absurd (by linarith) hlw
      have h2' : 0 < P.p * (P.vW - P.vS) * (P.Lam - (e.lw + e.ln)) :=
        mul_pos ha (sub_pos.mpr hlt)
      linarith
