-- Prove2me | solution 1 for UpperTheory.V.ZK.divHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:34:21.195132+00:00
-- url     : https://prove2.me/submissions/0a2504fc-17fa-41e7-bb5c-06d396d6ed2a

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_2d.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ValuationUnitNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
namespace UpperTheory.V.ZK
theorem _root_.solution (α : Fˣ) (P : HeightOneSpectrum (𝓞 F)) :
    divHom F (Additive.ofMul α) P = ordP P α := rfl
end UpperTheory.V.ZK
