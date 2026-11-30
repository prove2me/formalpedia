-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.psiG_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:40.563852+00:00
-- url     : https://prove2.me/submissions/95482b7e-fa2e-468d-a5e2-18c76e33a321

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_6b.hex_fd.Thm_GlobalTheory_CuspGL_psi_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PrimOrth
namespace GlobalTheory.Shin.PrimOrth
theorem _root_.solution {F : Type} [Field F] (S : F[X] → ℂ) (x : GL (Fin 0) F) : psiG S 0 x = S 1 := by
  unfold psiG
  rw [psi_eq]
  have hc : LinearMap.charpoly (Matrix.toLin' (x : Matrix (Fin 0) (Fin 0) F)) = 1 := by
    apply Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
    rw [LinearMap.charpoly_natDegree]; simp
  have he : IsEmpty {W : Submodule F (Fin 0 → F) // W ≠ ⊤ ∧
      ∀ v ∈ W, Matrix.toLin' (x : Matrix (Fin 0) (Fin 0) F) v ∈ W} := by
    refine ⟨fun W => W.2.1 (eq_top_iff.2 fun v _ => ?_)⟩
    rw [Subsingleton.elim v 0]; exact W.1.zero_mem
  rw [hc, finsum_of_isEmpty, sub_zero]
end GlobalTheory.Shin.PrimOrth
