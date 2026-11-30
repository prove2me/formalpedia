-- Prove2me | solution 1 for GlobalTheory.CoindKernel.kernel_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:19:38.793313+00:00
-- url     : https://prove2.me/submissions/dbbab868-a89b-4aaf-82df-f08b96365db0

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_31.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveKernelCoindIntertwiningMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
open GlobalTheory GlobalTheory.CoindKernel
variable {G : Type} [Group G] (P : Subgroup G) {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ P V)
variable (P' : Subgroup G) {V' : Type} [AddCommGroup V'] [Module ℂ V']
  (σ' : Representation ℂ P' V')
namespace GlobalTheory.CoindKernel
theorem _root_.solution (Φ : Representation.IntertwiningMap (Representation.coind P.subtype σ)
      (Representation.coind P'.subtype σ')) (g : G) (v : V) :
    kernel P σ P' σ' Φ g v = (Φ (delta P σ v)).1 g := rfl
end GlobalTheory.CoindKernel
