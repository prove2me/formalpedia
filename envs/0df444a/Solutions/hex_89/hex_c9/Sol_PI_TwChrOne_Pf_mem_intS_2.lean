-- Prove2me | solution 2 for PI.TwChrOne.Pf.mem_intS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:45.959534+00:00
-- url     : https://prove2.me/submissions/e00a6acc-ac7f-41b8-97c5-8631effb31a5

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
theorem solution {a : E} : a ∈ intS P ↔ IntAt P a := by 
  exact Iff.rfl
