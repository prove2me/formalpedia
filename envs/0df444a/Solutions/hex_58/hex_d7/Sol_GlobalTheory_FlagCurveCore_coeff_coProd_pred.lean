-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.coeff_coProd_pred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:22:49.880146+00:00
-- url     : https://prove2.me/submissions/181342d6-21c1-4678-9398-3d82dd3b617b

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_a9.hex_24.Thm_GlobalTheory_FlagCurveCore_coeff_prod_card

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
theorem _root_.solution {E R : Type} [DecidableEq E] [CommRing R] [Nontrivial R] (A : Finset E) (f : E → R) :
    (coProd A fun q => Polynomial.X - Polynomial.C (f q)).coeff (A.card - 1) = (A.card : R) := by
  rw [coProd, Polynomial.finset_sum_coeff, Finset.sum_congr rfl (g := fun _ => (1 : R))]
  · simp
  · intro p hp
    rw [← Finset.card_erase_of_mem hp, coeff_prod_card]
end GlobalTheory.FlagCurveCore
