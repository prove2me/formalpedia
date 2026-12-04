-- Prove2me | solution 1 for GlobalTheory.IdemAdj.cptOn_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:41:54.237227+00:00
-- url     : https://prove2.me/submissions/660295e4-b411-4b4b-ac58-8251d4eef8a3

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_53.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BarKHomSurjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.IdemAdj
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.IdemAdj
theorem _root_.solution (π : CuspSub E a) (k : Kinf E a) (φ : π.V) :
    cptOn π k φ = π.op (.cpt k) φ := rfl
end GlobalTheory.IdemAdj
