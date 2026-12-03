-- Prove2me | solution 1 for AgencyPassThrough.Pricing.condition_8_rewrite
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:46.848612+00:00
-- url     : https://prove2.me/submissions/0c08796e-f55f-4f13-b359-40e3079be7aa

import Definitions.hex_21.hex_58.Def_AgencyPassThrough_Pricing_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open AgencyPassThrough.Pricing

theorem solution (q : ℝ → ℝ) (D : Set ℝ)
    (hq : DemandStanding q D) (cs θW θB pB : ℝ)
    (hcs : 0 ≤ cs) (hθB0 : 0 ≤ θB)
    (hB : IsAgencyEq q D cs θB pB) :
    (lam q pB + θW * lam q pB * (1 - deriv (lam q) pB) < pB - cs ↔
      θW < θB * KB q cs θB pB) ∧
    (0 < cs → 0 < KB q cs θB pB) := by
  have hp : pB ∈ D := hB.1
  have he : 0 < pB - θB * lam q pB := hB.2.1
  have he0 : pB - θB * lam q pB ≠ 0 := ne_of_gt he
  have hr : 0 < 1 - deriv (lam q) pB := sub_pos.mpr (hq.A3_lam pB hp)
  have hr0 : 1 - deriv (lam q) pB ≠ 0 := ne_of_gt hr
  have hL : 0 < lam q pB := by
    unfold lam
    exact div_pos_of_neg_of_neg (neg_neg_of_pos (hq.q_pos pB hp)) (hq.A1 pB hp)
  have hfactor :
      cs * θB * lam q pB *
          (((1 - θB) * lam q pB + pB * (1 - deriv (lam q) pB)) /
            (pB - θB * lam q pB) ^ 2) =
        θB * KB q cs θB pB * lam q pB * (1 - deriv (lam q) pB) := by
    unfold KB alphaB
    field_simp [he0, hr0]
    <;> ring
  have hE : pB - cs =
      lam q pB + θB * KB q cs θB pB * lam q pB * (1 - deriv (lam q) pB) := by
    rw [hB.2.2, hfactor]
  constructor
  · rw [hE, add_lt_add_iff_left, mul_lt_mul_iff_left₀ hr, mul_lt_mul_iff_left₀ hL]
  · intro hc
    unfold KB alphaB
    apply mul_pos (div_pos (div_pos hc he) hr)
    have hx : 0 ≤ lam q pB - pB * deriv (lam q) pB :=
      sub_nonneg.mpr (hq.A4 pB hp)
    have hfrac : 0 ≤ (lam q pB - pB * deriv (lam q) pB) /
        (pB - θB * lam q pB) := div_nonneg hx (le_of_lt he)
    linarith
