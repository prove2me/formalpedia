-- Prove2me | solution 1 for TradeAgentNV.equation_31
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T17:56:12.742252+00:00
-- url     : https://prove2.me/submissions/a3cdb820-de3c-44ab-95c7-bc8354f74100

import Mathlib
import Definitions.hex_d6.hex_49.Def_TradeAgentNV_winProb
import Definitions.hex_ec.hex_bf.Def_TradeAgentNV_expProfit
import Definitions.hex_48.hex_17.Def_TradeAgentNV_expBenefit
import Theorems.hex_36.hex_58.Thm_TradeAgentNV_equation_4

open MeasureTheory ProbabilityTheory TradeAgentNV

theorem solution
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z U : Ω → ℝ) (hZ : Measurable Z) (hU : Measurable U) (hZU : IndepFun Z U P)
    (hZ0 : P.real {ω | Z ω ≤ 0} = 0)
    (w' : ℝ → ℝ)
    (hw : ∀ b, 0 ≤ b → HasDerivWithinAt (winProb P Z) (w' b) (Set.Ici 0) b)
    (hw'pos : ∀ b, 0 ≤ b → 0 < w' b)
    (hU01 : ∀ᵐ ω ∂P, U ω ∈ Set.Icc (0 : ℝ) 1) (hEU : 0 < ∫ ω, U ω ∂P)
    (r t h π D q : ℝ) (hr : 0 < r) (ht : 0 < t) (hh : 0 < h) (hπ : 0 < π) (hD : 0 < D)
    (hq : 0 < q) (hrtπ : 0 < r - t + π) :
    ∀ b, 0 ≤ b →
      HasDerivWithinAt (fun b => expProfit P Z U r t h π D q b)
        (w' b * expBenefit P U r t h π D q - w' b * b * q - winProb P Z b * q) (Set.Ici 0) b ∧
      w' b * expBenefit P U r t h π D q - w' b * b * q - winProb P Z b * q =
        w' b * q * (expBenefit P U r t h π D q / q - b - winProb P Z b / w' b) := by
  have heq4 := equation_4 Ω P Z U hZ hU hZU hZ0 w' hw hw'pos hU01 hEU
    r t h π D q hr ht hh hπ hD hq hrtπ
  intro b hb
  constructor
  · have h1 : HasDerivWithinAt (winProb P Z) (w' b) (Set.Ici 0) b := hw b hb
    have h2 : HasDerivWithinAt (fun x : ℝ => expBenefit P U r t h π D q - x * q)
        (0 - 1 * q) (Set.Ici 0) b :=
      (hasDerivWithinAt_const b (Set.Ici 0) (expBenefit P U r t h π D q)).sub
        ((hasDerivWithinAt_id b (Set.Ici 0)).mul_const q)
    have h3 : HasDerivWithinAt
        (fun x : ℝ => winProb P Z x * (expBenefit P U r t h π D q - x * q) - π * D)
        (w' b * (expBenefit P U r t h π D q - b * q) + winProb P Z b * (0 - 1 * q) - 0)
        (Set.Ici 0) b :=
      (h1.mul h2).sub (hasDerivWithinAt_const b (Set.Ici 0) (π * D))
    have h4 : w' b * (expBenefit P U r t h π D q - b * q) + winProb P Z b * (0 - 1 * q) - 0 =
        w' b * expBenefit P U r t h π D q - w' b * b * q - winProb P Z b * q := by ring
    rw [h4] at h3
    exact h3.congr (fun x hx => heq4 x hx) (heq4 b hb)
  · have hw'ne : w' b ≠ 0 := (hw'pos b hb).ne'
    have hqne : q ≠ 0 := hq.ne'
    field_simp
