-- Prove2me | solution 1 for GlobalTheory.FlagPoly.CoinvTop.pSum_mem_pSumIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:29:34.253302+00:00
-- url     : https://prove2.me/submissions/85112ca0-0aa2-4858-9785-3ddaecb636a2

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighDegreeInPowerSumIdealStatement
import Definitions.hex_0d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.CoinvTop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.CoinvTop
theorem _root_.solution (τ : ι) {k : ℕ} (hk : k ∈ Set.Icc 1 N) : pSum τ k ∈ pSumIdeal ι N := by
  refine ⟨fun τ' k' => if τ' = τ ∧ k' = k then 1 else 0, ?_⟩
  have hk' : k ∈ Finset.Icc 1 N := by simpa using hk
  rw [Finset.sum_eq_single τ, Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd hk' h
  · intro b _ hb; simp [hb]
  · simp
end GlobalTheory.FlagPoly.CoinvTop
