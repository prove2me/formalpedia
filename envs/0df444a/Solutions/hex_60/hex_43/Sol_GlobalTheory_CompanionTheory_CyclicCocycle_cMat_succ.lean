-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CyclicCocycle.cMat_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:59.693219+00:00
-- url     : https://prove2.me/submissions/8149ce60-ae80-4025-9eb1-2a7b4987e9a3

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_05.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormCentralizerIdentification
import Theorems.hex_20.hex_5e.Thm_PositivityTheory_Rg_Tf_Loc_map_twNorm
import Theorems.hex_e3.hex_fc.Thm_PositivityTheory_Rg_Tf_Loc_twNorm_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CyclicCocycle
variable {k E : Type*} [Field k] [Field E] [Algebra k E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.CyclicCocycle
theorem _root_.solution (σ : E ≃ₐ[k] E) (u : GL (Fin n) E) (i : ℕ) :
    (u : Matrix (Fin n) (Fin n) E) * (cMat σ u i).map σ = cMat σ u (i + 1) := by
  have h : u * sigmaGL σ (twNorm (sigmaGL σ) i u) = twNorm (sigmaGL σ) (i + 1) u := by
    rw [map_twNorm, twNorm_succ]
    group
  exact congrArg Units.val h
end GlobalTheory.CompanionTheory.CyclicCocycle
