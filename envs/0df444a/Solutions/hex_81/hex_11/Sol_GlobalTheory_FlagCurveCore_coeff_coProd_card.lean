-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.coeff_coProd_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:14:01.32076+00:00
-- url     : https://prove2.me/submissions/cb7ae085-df07-48e4-abc3-1373950fcd7e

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
theorem _root_.solution {E R : Type} [DecidableEq E] [CommRing R] [Nontrivial R] (A : Finset E) (f : E → R) :
    (coProd A fun q => Polynomial.X - Polynomial.C (f q)).coeff A.card = 0 := by
  rw [coProd, Polynomial.finset_sum_coeff]
  refine Finset.sum_eq_zero fun p hp => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  rw [Polynomial.natDegree_finset_prod_X_sub_C_eq_card]
  exact Finset.card_erase_lt_of_mem hp
end GlobalTheory.FlagCurveCore
