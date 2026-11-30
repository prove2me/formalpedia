-- Prove2me | solution 1 for GlobalTheory.FlagPoly.pderiv_pSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:44:54.734061+00:00
-- url     : https://prove2.me/submissions/dee2fd39-a8b2-48b8-9d1b-a8f596294009

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_ac.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly
namespace GlobalTheory.FlagPoly
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ σ : ι) (i : Fin N) (k : ℕ) :
    pderiv (τ, i) (pSum σ k : Pol ι N) =
      if σ = τ then C (k : ℝ) * X (τ, i) ^ (k - 1) else 0 := by
  unfold pSum
  rw [map_sum]
  simp only [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, Prod.mk.injEq]
  by_cases h : σ = τ
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · simp [h]
end GlobalTheory.FlagPoly
