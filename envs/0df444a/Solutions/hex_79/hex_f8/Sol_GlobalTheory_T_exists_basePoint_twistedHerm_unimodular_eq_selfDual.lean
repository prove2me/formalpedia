-- Prove2me | solution 1 for GlobalTheory.T.exists_basePoint_twistedHerm_unimodular_eq_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:18:48.30427+00:00
-- url     : https://prove2.me/submissions/db6b05c8-c888-49fe-bee7-c559b4919c57

import Mathlib
import Definitions.hex_21.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasePointTwistedHermUnimodularEqSelfDual
import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_30.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasePointTwistedHermUnimodularEqSelfDualStatement
import Theorems.hex_fb.hex_41.Thm_GlobalTheory_UnitLemma_TwistUnitAny_twisted_unit_eq_unit_any


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : GlobalTheory.UnitLemma.UQ) (B : GlobalTheory.UnitLemma.InvAlg K), B.g * B.σ B.g = 1 → B.P.Separable → ∀ ε : B.A, (ε = 1 ∨ ε = -1) → ∃ β₀ : B.Aˣ, B.σ (β₀ : B.A) = β₀ * (ε * B.g) ∧ ∀ x : B.Aˣ, B.σ (x : B.A) = x → {L : Submodule K.O B.A | GlobalTheory.UnitLemma.IsLat K.O K.E L ∧ ∀ z, z ∈ L ↔ ∀ y ∈ L, B.herm ((β₀ : B.A) * x) y z ∈ (algebraMap K.O K.E).range} = B.X x := by
  first | exact @GlobalTheory.UnitLemma.TwistUnitAny.twisted_unit_eq_unit_any | exact GlobalTheory.UnitLemma.TwistUnitAny.twisted_unit_eq_unit_any | (intros; apply GlobalTheory.UnitLemma.TwistUnitAny.twisted_unit_eq_unit_any <;> assumption)
end _root_.GlobalTheory.T
