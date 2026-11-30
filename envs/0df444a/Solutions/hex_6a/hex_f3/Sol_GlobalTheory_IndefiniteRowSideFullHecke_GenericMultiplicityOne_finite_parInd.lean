-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne.finite_parInd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:58:55.830296+00:00
-- url     : https://prove2.me/submissions/304680da-064d-4e5a-8154-770bf02abdbd

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_b5.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericMultiplicityOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne
open Formalism.L2.DIV GlobalTheory.FinGL NumberField
variable {E : Type} [Field E] [NumberField E]
attribute [local instance] resField
attribute [local instance] finite_res
namespace GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne
theorem _root_.solution {F : Type} [Field F] [Finite F] {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (b : Fin r → ℕ) (σ : Representation ℂ (blockTri (κ := F) b) V) :
    FiniteDimensional ℂ (Representation.coindV (blockTri (κ := F) b).subtype σ) := inferInstance
end GlobalTheory.IndefiniteRowSideFullHecke.GenericMultiplicityOne
