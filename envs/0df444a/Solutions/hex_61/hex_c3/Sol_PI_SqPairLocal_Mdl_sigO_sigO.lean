-- Prove2me | solution 1 for PI.SqPairLocal.Mdl.sigO_sigO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:38:12.421706+00:00
-- url     : https://prove2.me/submissions/0f12fc43-8fc5-449a-a640-1ebbdc1608fb

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
import Theorems.hex_02.hex_b9.Thm_PI_SqPairLocal_Mdl_sigO_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum WithZero IsLocalRing Topology Filter
open PI PI.SqPairLocal PI.SqPairLocal.Mdl
open PI.SqPairLocal Formalism.BasicNotions.Examples₂
variable {E : Type} [Field E] [NumberField E] [StarRing E] (v : HeightOneSpectrum (𝓞 E))
variable (hv : v.asIdeal.comap (cj E) = v.asIdeal)
namespace PI.SqPairLocal.Mdl
theorem _root_.solution (x : v.adicCompletionIntegers E) : sigO v hv (sigO v hv x) = x := by
  rw [sigO_apply, sigO_apply]
  exact sigR_sigR v hv x
end PI.SqPairLocal.Mdl
