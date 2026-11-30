-- Prove2me | solution 1 for GlobalTheory.Nrd.reducedNormHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:19.960702+00:00
-- url     : https://prove2.me/submissions/b22c8a6d-8d4f-4b52-bcbf-bb6e2d91a753

import Mathlib
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
import Definitions.hex_58.hex_b7.Def_GroundTheory_Brauer_SkolemNoether
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_5a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGenMatIsHomogeneous
import Definitions.hex_5b.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LandherrCSA
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsReducedNormOfReducedNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nrd
open scoped TensorProduct
variable {F C : Type} [Field F] [Ring C] [Algebra F C] [FiniteDimensional F C]
    [Algebra.IsCentral F C] [IsSimpleRing C]
namespace GlobalTheory.Nrd
theorem _root_.solution (x : C) : reducedNormHom F C x = reducedNorm F C x := rfl
end GlobalTheory.Nrd
