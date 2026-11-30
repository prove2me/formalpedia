-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.unitPar_add_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:14:27.61584+00:00
-- url     : https://prove2.me/submissions/42b93bf1-a10f-48c8-9a99-196cc8fcdf43

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Theorems.hex_68.hex_29.Thm_GlobalTheory_Shin_PrimOrth_inParM_add_iff
import Theorems.hex_1d.hex_90.Thm_GlobalTheory_Shin_PrimOrth_isUnit_add_iff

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
theorem _root_.solution {a n : ℕ} (M H : Matrix (Fin n) (Fin n) F)
    (hH : Matrix.toLin' H ∈ nilRad (headSub a n)) :
    (IsUnit (M + H) ∧ InParM a (M + H)) ↔ (IsUnit M ∧ InParM a M) := by
  rw [inParM_add_iff M H hH]
  constructor
  · rintro ⟨hu, hp⟩; exact ⟨(isUnit_add_iff M H hH hp).1 hu, hp⟩
  · rintro ⟨hu, hp⟩; exact ⟨(isUnit_add_iff M H hH hp).2 hu, hp⟩
end GlobalTheory.Shin.PrimOrth
