-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.intF_of_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:10:02.462538+00:00
-- url     : https://prove2.me/submissions/fe19c689-b3fb-4204-9af1-621dad9ffdec

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (a : 𝓞 F) : IntF (algebraMap (𝓞 F) F a) := fun v => by
  show ((algebraMap (𝓞 F) F a : F) : v.adicCompletion F) ∈ _
  exact coe_algebraMap_mem (𝓞 F) F v a
end PI.IwaMeasEx.Wau
