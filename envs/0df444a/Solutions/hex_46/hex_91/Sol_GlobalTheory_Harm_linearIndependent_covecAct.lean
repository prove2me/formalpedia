-- Prove2me | solution 1 for GlobalTheory.Harm.linearIndependent_covecAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:29:03.994203+00:00
-- url     : https://prove2.me/submissions/ea6653df-2fc5-4626-a696-396c5b5cef10

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {T κ : Type*} [Fintype T] {p q n : ℕ}
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution {R ι : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (g : GL κ R) {ε : ι → κ → R} (hε : LinearIndependent R ε) :
    LinearIndependent R fun a => covecAct g (ε a) := by
  refine hε.map' (Matrix.vecMulLinear ((g⁻¹ : GL κ R) : Matrix κ κ R)) ?_
  rw [LinearMap.ker_eq_bot]
  exact Matrix.vecMul_injective_of_isUnit (Units.isUnit _)
end GlobalTheory.Harm
