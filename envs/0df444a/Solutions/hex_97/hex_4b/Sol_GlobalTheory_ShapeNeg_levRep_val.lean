-- Prove2me | solution 1 for GlobalTheory.ShapeNeg.levRep_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:49:13.014493+00:00
-- url     : https://prove2.me/submissions/8ed8bddb-9c16-4c88-9a58-d4b536ad2aaa

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
variable {M}
variable {G : Type} [Group G]
namespace GlobalTheory.ShapeNeg
theorem _root_.solution (ρ : Representation O G M) (c : O) (g : G) (x : Lev M c) :
    (levRep ρ c g x).val = ρ g x.val := rfl
end GlobalTheory.ShapeNeg
