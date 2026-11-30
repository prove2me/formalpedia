-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.exists_fibPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:40:56.176363+00:00
-- url     : https://prove2.me/submissions/3aa34122-f918-48eb-bba6-8966c40b1ecc

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_6d.hex_71.Thm_GlobalTheory_FlagCurveCore_chExp_eq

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
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagCurveCore
theorem _root_.solution {j : ℕ} (hj : j < N) :
    ∃ k : ℝ, fibPt ι N j = monomial (chExp (blkOf j) (fun x : ι × Fin N => (x.2 : ℕ)) Finset.univ) k := by
  refine ⟨∏ x : ι × Fin N, (-1) ^ (chExp (blkOf j) (fun x : ι × Fin N => (x.2 : ℕ)) Finset.univ x), ?_⟩
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_prod, ← Finset.prod_mul_distrib, fibPt]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← chExp_eq hj, neg_pow, map_pow, map_neg, map_one]
end GlobalTheory.FlagCurveCore
