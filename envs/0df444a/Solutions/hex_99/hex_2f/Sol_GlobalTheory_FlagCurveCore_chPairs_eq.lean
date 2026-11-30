-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.chPairs_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:22:40.030878+00:00
-- url     : https://prove2.me/submissions/08138cba-1ecc-408b-9fb4-20cf07792ccd

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_a0.hex_c9.Thm_GlobalTheory_FlagCurveCore_ends_apply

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
theorem _root_.solution (j : ℕ) :
    chPairs (blkOf j) (fun x : ι × Fin N => (x.2 : ℕ)) Finset.univ = (winSet ι N j).map ends := by
  ext ⟨⟨s, a⟩, ⟨t, b⟩⟩
  simp only [chPairs, blkOf, winSet, ends_apply, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_map, Prod.mk.injEq, decide_eq_decide, Fin.lt_def]
  constructor
  · rintro ⟨⟨rfl, h1⟩, h2⟩
    exact ⟨(s, a, b), ⟨h2, by simp only; omega⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨⟨u, a', b'⟩, ⟨h1, h2⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    simp only at h1 h2 ⊢
    exact ⟨⟨trivial, by omega⟩, h1⟩
end GlobalTheory.FlagCurveCore
