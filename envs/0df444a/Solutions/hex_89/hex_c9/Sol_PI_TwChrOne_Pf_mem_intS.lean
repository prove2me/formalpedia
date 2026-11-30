-- Prove2me | solution 1 for PI.TwChrOne.Pf.mem_intS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:21:41.100484+00:00
-- url     : https://prove2.me/submissions/c23e6549-024d-45b7-8dd8-f05df150b6c2

import Definitions.hex_12.hex_d7.Def_Formalism_PeriodIntegrals_TwChrOne
import Definitions.hex_c2.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TwistedCharacterOne_IsIntegralAtSuperdiagonalSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open PI PI.TwChrOne PI.TwChrOne.Pf
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
namespace PI.TwChrOne.Pf
theorem _root_.solution {a : E} : a ∈ intS P ↔ IntAt P a := Iff.rfl
end PI.TwChrOne.Pf
