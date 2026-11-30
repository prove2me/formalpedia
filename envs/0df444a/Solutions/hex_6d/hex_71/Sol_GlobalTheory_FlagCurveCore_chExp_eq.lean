-- Prove2me | solution 1 for GlobalTheory.FlagCurveCore.chExp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:32:12.511137+00:00
-- url     : https://prove2.me/submissions/24bc957e-47e6-4ed1-acdc-aec76dc392c8

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_88.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WinSet
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_1e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumCoeffWindowCrossingFiberPoint
import Theorems.hex_0e.hex_28.Thm_GlobalTheory_FlagCurveCore_sum_fin_ite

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
theorem _root_.solution {j : ℕ} (hj : j < N) (x : ι × Fin N) :
    chExp (blkOf j) (fun x : ι × Fin N => (x.2 : ℕ)) Finset.univ x =
      if (x.2 : ℕ) < j then j - 1 - (x.2 : ℕ) else N - 1 - (x.2 : ℕ) := by
  obtain ⟨s, i⟩ := x
  have h : chExp (blkOf j) (fun x : ι × Fin N => (x.2 : ℕ)) Finset.univ (s, i) =
      ∑ b : Fin N, (if ((i : ℕ) < j ↔ (b : ℕ) < j) ∧ (i : ℕ) < b then 1 else 0 : ℕ) := by
    rw [chExp, Finsupp.finset_sum_apply, chPairs, Finset.sum_filter, Finset.univ_product_univ, Fintype.sum_prod_type,
      Finset.sum_eq_single (s, i), Fintype.sum_prod_type, Finset.sum_eq_single s]
    · simp [blkOf]
    · intro t _ ht
      simp [blkOf, Ne.symm ht]
    · simp
    · intro y _ hy
      simp [Finsupp.single_apply, hy]
    · simp
  rw [h]
  have := i.2
  dsimp only
  split_ifs with hi
  · rw [sum_fin_ite (fun b => ((i : ℕ) < j ↔ b < j) ∧ (i : ℕ) < b) (i + 1) j (fun b => by omega)]
    omega
  · rw [sum_fin_ite (fun b => ((i : ℕ) < j ↔ b < j) ∧ (i : ℕ) < b) (i + 1) N (fun b => by omega)]
    omega
end GlobalTheory.FlagCurveCore
