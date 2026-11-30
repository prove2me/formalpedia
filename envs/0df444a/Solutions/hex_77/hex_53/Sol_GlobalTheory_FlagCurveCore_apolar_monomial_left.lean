-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.apolar_monomial_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:14:05.521556+00:00
-- url     : https://prove2.me/submissions/aedfaa04-9086-47dd-96f2-48a991251ed0

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_c7.hex_6e.Thm_GlobalTheory_FlagFormDeg_apolar_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm GlobalTheory.FlagCurve GlobalTheory.FlagFormDeg Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagCurveCore
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution {V : Type} [Fintype V] [DecidableEq V] (e : V →₀ ℕ) (k : ℝ) (Q : MvPolynomial V ℝ) :
    apolar (monomial e k) Q = (k * ∏ x, ((e x).factorial : ℝ)) * coeff e Q := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u a =>
    rw [apolar_monomial, coeff_monomial, coeff_monomial]
    by_cases h : e = u
    · subst h
      simp only [if_true]
      ring
    · simp [h, Ne.symm h]
  | add p q hp hq => simp [hp, hq, mul_add]
end GlobalTheory.FlagCurveCore
