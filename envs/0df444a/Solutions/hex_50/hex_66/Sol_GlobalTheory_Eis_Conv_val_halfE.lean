-- Prove2me | solution 1 for GlobalTheory.Eis.Conv.val_halfE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:15:52.895214+00:00
-- url     : https://prove2.me/submissions/16981b33-6ec2-4d09-b171-2a6cd235442a

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open scoped TensorProduct
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.Eis.Conv
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [Algebra F E] :
    (halfE F E).1 = (halfInf F).1 ⊗ₜ[F] (1 : E) := rfl
end GlobalTheory.Eis.Conv
