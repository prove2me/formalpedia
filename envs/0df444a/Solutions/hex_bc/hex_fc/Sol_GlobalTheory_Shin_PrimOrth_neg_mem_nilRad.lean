-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.neg_mem_nilRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:18.870615+00:00
-- url     : https://prove2.me/submissions/fdde5e39-5c86-4768-9cf6-ec1a48d03d3e

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot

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
theorem _root_.solution {V : Type} [AddCommGroup V] [Module F V] {A : Submodule F V} {h : Module.End F V}
    (hh : h ∈ nilRad A) : -h ∈ nilRad A := by
  simp only [nilRad, Set.mem_setOf_eq] at hh ⊢
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · simpa using A.neg_mem (hh.1 x)
  · simp [hh.2 x hx]
end GlobalTheory.Shin.PrimOrth
