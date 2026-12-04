-- Prove2me | solution 1 for ProductSupport.PBCFirstBest.fb_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-04T14:55:14.202963+00:00
-- url     : https://prove2.me/submissions/2d6ac2d2-8f60-40ff-9148-a647f3946513

import Mathlib
import Definitions.hex_4b.hex_c5.Def_ProductSupport_PBCFirstBest_Model

open ProductSupport ProductSupport.PBCFirstBest

/-- The supplier's payoff is the single-contract (full-information) profit
minus the customer's payoff. -/
lemma suppPayoff_split (P : Params) (lam : ℝ) (k : Contract) :
    suppPayoff P lam k = scProfit P lam k.mu - custPayoff P lam k := by
  unfold suppPayoff scProfit custPayoff
  ring

namespace P2MHole01_63694c3e
lemma scProfit_mu0_eq_Pi0 (P : Params) (lam : ℝ) :
    scProfit P lam (Real.sqrt (P.r * lam / P.c)) = Pi0 P lam := by
  rfl

theorem solution (P : Params) (hS : P.Standing) (lam : ℝ) (hl : (0 : ℝ) < lam) (mu : ℝ)
  (hmu : (0 : ℝ) < mu) : scProfit P lam mu ≤ Pi0 P lam := by
  rcases hS with ⟨hr, hc, hcr, hll, hlh, hb1, hb2, hM1, hM2⟩
  have hlam : 0 < lam := hl
  set s : ℝ := Real.sqrt (P.r * lam / P.c) with hs
  have hspos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hrl : P.r * lam = P.c * s ^ 2 := by
    rw [show s = Real.sqrt (P.r * lam / P.c) from hs,
      (Real.sq_sqrt (by positivity))]
    field_simp [hc.ne']
  have h6 : 2 * s * mu ≤ mu ^ 2 + s ^ 2 := by
    nlinarith [sq_nonneg (mu - s)]
  have h12 : 2 * s ≤ mu + s ^ 2 / mu := by
    have eq : 2 * s = mu + s ^ 2 / mu - (mu - s) ^ 2 / mu := by
      field_simp [hmu.ne']
      ring
    rw [eq]
    have h12a : 0 ≤ (mu - s) ^ 2 / mu := div_nonneg (sq_nonneg (mu - s)) (le_of_lt hmu)
    linarith
  have h1 : P.r * lam / s + P.c * s ≤ P.r * lam / mu + P.c * mu := by
    calc
      P.r * lam / s + P.c * s = P.c * s ^ 2 / s + P.c * s := by rw [hrl]
      _ = P.c * s + P.c * s := by field_simp [hspos.ne']
      _ = 2 * P.c * s := by ring
      _ = P.c * (2 * s) := by ring
      _ ≤ P.c * (mu + s ^ 2 / mu) := by
        exact mul_le_mul_of_nonneg_left h12 (le_of_lt hc)
      _ = P.c * mu + P.c * (s ^ 2 / mu) := by ring
      _ = P.c * mu + (P.c * s ^ 2) / mu := by ring
      _ = P.c * mu + (P.r * lam) / mu := by rw [hrl]
      _ = P.r * lam / mu + P.c * mu := by ring
  have h1b : P.r * (lam / s) + P.c * s ≤ P.r * (lam / mu) + P.c * mu := by
    ring_nf at h1 ⊢
    exact h1
  have h4 : P.r * uptime lam mu - P.c * mu ≤ P.r * uptime lam s - P.c * s := by
    rw [uptime, uptime, mul_sub, mul_sub]
    simp only [mul_one]
    linarith [h1b]
  calc
    scProfit P lam mu = P.r * uptime lam mu - P.cr * lam - P.c * mu := rfl
    _ = P.r * uptime lam mu - P.c * mu - P.cr * lam := by ring
    _ ≤ P.r * uptime lam s - P.c * s - P.cr * lam := sub_le_sub_right h4 (P.cr * lam)
    _ = scProfit P lam s := by unfold scProfit; ring
    _ = Pi0 P lam := by rfl
end P2MHole01_63694c3e

-- riskiest: the single-type relaxation of Proposition 5(i).
lemma scProfit_le_Pi0 (P : Params) (hS : P.Standing) (lam : ℝ) (hl : 0 < lam)
    (mu : ℝ) (hmu : 0 < mu) :
    scProfit P lam mu ≤ Pi0 P lam := by
  (first | exact P2MHole01_63694c3e.solution P hS lam hl mu hmu | (apply P2MHole01_63694c3e.solution <;> assumption))

theorem solution (P : Params) (hS : P.Standing) (m : Menu)
    (hm : m.Feasible P) :
    objective P m ≤
      P.β * (Pi0 P P.lamL - P.ML) +
      (1 - P.β) * (Pi0 P P.lamH - P.MH) := by
  have hSt := hS
  obtain ⟨hr, hc, hcr, hlL, hlLH, hβ0, hβ1, hMH, hMHML⟩ := hS
  obtain ⟨hL_v, hL_mu, hH_v, hH_mu, hIRL, hIRH, _, _⟩ := hm
  have hlH : 0 < P.lamH := lt_trans hlL hlLH
  have h1 : scProfit P P.lamL m.L.mu ≤ Pi0 P P.lamL :=
    scProfit_le_Pi0 P hSt P.lamL hlL m.L.mu hL_mu
  have h2 : scProfit P P.lamH m.H.mu ≤ Pi0 P P.lamH :=
    scProfit_le_Pi0 P hSt P.lamH hlH m.H.mu hH_mu
  have hA : scProfit P P.lamL m.L.mu - custPayoff P P.lamL m.L ≤ Pi0 P P.lamL - P.ML :=
    sub_le_sub h1 hIRL
  have hB : scProfit P P.lamH m.H.mu - custPayoff P P.lamH m.H ≤ Pi0 P P.lamH - P.MH :=
    sub_le_sub h2 hIRH
  have hobj : objective P m =
      P.β * (scProfit P P.lamL m.L.mu - custPayoff P P.lamL m.L) +
      (1 - P.β) * (scProfit P P.lamH m.H.mu - custPayoff P P.lamH m.H) := by
    rw [objective, suppPayoff_split, suppPayoff_split]
  calc
    objective P m = _ := hobj
    _ ≤ P.β * (Pi0 P P.lamL - P.ML) + (1 - P.β) * (Pi0 P P.lamH - P.MH) := by
      gcongr
