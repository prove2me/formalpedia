-- Prove2me | solution 1 for GlobalTheory.EtC.MuTw.eta_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T14:05:46.092164+00:00
-- url     : https://prove2.me/submissions/11b33964-83fb-420b-ae0b-2e5b2281585c

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_0c.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveMultiplicativeGroupSectionsUnits
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw
variable (q : ℕ) [NeZero q]
namespace GlobalTheory.EtC.MuTw
theorem _root_.solution (A : CommRingCat.{0}) (ζ : Prim q A) (c : ULift.{1} (ZMod q)) :
    ((eta q).app A).hom (Submodule.Quotient.mk (Finsupp.single ζ c)) = ⟨c.down • Additive.ofMul (root q ζ)⟩ :=
  etaLin_single q A ζ c
end GlobalTheory.EtC.MuTw
