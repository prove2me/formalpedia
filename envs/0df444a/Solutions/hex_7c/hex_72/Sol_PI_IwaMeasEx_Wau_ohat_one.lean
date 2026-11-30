-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.ohat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:07.000356+00:00
-- url     : https://prove2.me/submissions/fd570c20-7c97-4c8f-98e8-e16163530c67

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped TensorProduct
variable {F : Type} [Field F] [NumberField F]
namespace PI.IwaMeasEx.Wau
theorem _root_.solution : (1 : FiniteAdeleRing (𝓞 F) F) ∈ Ohat F :=
  fun v => by
    show (1 : v.adicCompletion F) ∈ _
    exact one_mem _
end PI.IwaMeasEx.Wau
