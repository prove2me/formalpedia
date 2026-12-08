-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_stopped_terminal_lower_envelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:24:32.784907+00:00
-- url     : https://prove2.me/submissions/3e2d5116-d531-4f30-ab18-d1caff06a5e2

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal _root_.Classical
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ)
    (q S K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K) (f : ℝ → ℝ)
    (hf : ∀ z, S+K*z ≤ f z)
    (x : ℝ) (A : LoeffenRenaud2010.admissible X x D)
    (w : Ω) (T s : ℝ≥0) (hs : s ≤ T)
    (hR : (s:ℝ≥0∞) ≤ ruinTime X x D w)
    (h0 : s = 0 → ruinTime X x D w = 0) :
    let τ := ruinTime X x D w
    let V := Real.exp (-q*(s:ℝ)) *
      f (if s = 0 then x-rightLimit D 0 w else riskProcess X x D s w)
    (if (s:ℝ≥0∞)=τ then LoeffenRenaud2010.discountedTerminal X q x S K D w
     else -|S| *Real.exp (-q*(s:ℝ))) ≤ V := by
  let τ := ruinTime X x D w
  let z := if s = 0 then x-rightLimit D 0 w else riskProcess X x D s w
  change (if (s:ℝ≥0∞)=τ then LoeffenRenaud2010.discountedTerminal X q x S K D w
     else -|S| *Real.exp (-q*(s:ℝ))) ≤ Real.exp (-q*(s:ℝ))*f z
  by_cases h : (s:ℝ≥0∞)=τ
  · have hfin : τ ≠ ⊤ := by rw [← h]; exact ENNReal.coe_ne_top
    have hr : τ.toReal = (s:ℝ) := by rw [← h,ENNReal.coe_toReal]
    have hn : τ.toNNReal = s := by rw [← h,ENNReal.toNNReal_coe]
    have hZ : z = LoeffenRenaud2010.terminalSurplus X x D w := by
      unfold LoeffenRenaud2010.terminalSurplus
      change z = x+X.X τ.toNNReal w-rightLimit D τ.toNNReal w
      rw [hn]
      by_cases hs0 : s = 0
      · simp [z,hs0,X.X_zero]
      · simp [z,hs0,riskProcess,A.2 w s (pos_iff_ne_zero.mpr hs0) h]
    simp only [if_pos h,LoeffenRenaud2010.discountedTerminal]
    change (if τ=⊤ then 0 else Real.exp (-q*τ.toReal)*(S+K*LoeffenRenaud2010.terminalSurplus X x D w)) ≤ _
    rw [if_neg hfin,hr,← hZ]
    exact mul_le_mul_of_nonneg_left (hf z) (Real.exp_nonneg _)
  · have hs0 : s ≠ 0 := by
      intro hh
      apply h
      change (s:ℝ≥0∞) = ruinTime X x D w
      rw [hh,h0 hh]
      rfl
    have hNon : 0 ≤ z := by
      dsimp [z]
      rw [if_neg hs0]
      by_contra hn
      have hNeg : riskProcess X x D s w < 0 := not_le.mp hn
      have h' : τ ≤ (s:ℝ≥0∞) :=
        iInf_le_of_le s (iInf_le_of_le hNeg le_rfl)
      exact h (le_antisymm hR h')
    rw [if_neg h,mul_comm (-|S|)]
    exact mul_le_mul_of_nonneg_left
      ((neg_abs_le S).trans ((le_add_of_nonneg_right (mul_nonneg hK hNon)).trans (hf z)))
      (Real.exp_nonneg _)
