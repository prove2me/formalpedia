-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.coeff_prod_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:12:05.609183+00:00
-- url     : https://prove2.me/submissions/30f6e293-92b6-4b4e-8944-a158613d6098

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint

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
variable {σ β : Type} [DecidableEq σ] [DecidableEq β]
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution {E R : Type} [CommRing R] [Nontrivial R] (A : Finset E) (f : E → R) :
    (∏ q ∈ A, (Polynomial.X - Polynomial.C (f q))).coeff A.card = 1 := by
  have h := (Polynomial.monic_prod_X_sub_C f A).coeff_natDegree
  rwa [Polynomial.natDegree_finset_prod_X_sub_C_eq_card] at h
end GlobalTheory.FlagCurveCore
