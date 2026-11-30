-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.entry_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:55:06.858801+00:00
-- url     : https://prove2.me/submissions/d64c841a-647d-4f72-97f1-485920139564

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_cb.hex_b5.Thm_GlobalTheory_Shin_PrimOrth_mem_headSub
import Theorems.hex_ae.hex_e4.Thm_GlobalTheory_Shin_PrimOrth_single_mem_headSub
import Theorems.hex_79.hex_6b.Thm_P2M_GlobalTheory_Shin_PrimOrth_toLin__apply_single_e4f6d4b05bc5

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
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.PrimOrth
theorem _root_.solution {a n : ℕ} (H : Matrix (Fin n) (Fin n) F)
    (hH : Matrix.toLin' H ∈ nilRad (headSub a n)) (i j : Fin n) (hij : a ≤ (i : ℕ) ∨ (j : ℕ) < a) :
    H i j = 0 := by
  simp only [nilRad, Set.mem_setOf_eq] at hH
  rw [← toLin'_apply_single H i j]
  rcases hij with hi | hj
  · exact (mem_headSub _).1 (hH.1 _) i hi
  · rw [hH.2 _ (single_mem_headSub j hj)]; rfl
end GlobalTheory.Shin.PrimOrth
