-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism.isoGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:54:29.773089+00:00
-- url     : https://prove2.me/submissions/a8e89ceb-071f-49b3-bda6-9720b8936007

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
open Formalism.L2.DIV GlobalTheory.FinGL Matrix
variable {F : Type} [Field F] {r d : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
theorem _root_.solution {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (ρ : Representation ℂ (GL (Fin d) F) W) (ρ' : Representation ℂ (GL (Fin d) F) W') :
    IsoGL ρ ρ' ↔ Nonempty (Representation.Equiv ρ ρ') :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩
end GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
