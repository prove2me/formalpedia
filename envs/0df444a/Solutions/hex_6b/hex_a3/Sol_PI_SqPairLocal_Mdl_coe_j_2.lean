-- Prove2me | solution 2 for PI.SqPairLocal.Mdl.coe_j
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:12:32.700706+00:00
-- url     : https://prove2.me/submissions/eb7b8857-c817-463d-b02d-4c431a87269c

import Definitions.hex_d7.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_PowerSeriesExpansionImageDenseWithDenominator
import Definitions.hex_b6.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairLocal_DetectIdeal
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
theorem solution (r : 𝓞 E) :
    ((algebraMap (𝓞 E) (v.adicCompletionIntegers E) r : v.adicCompletionIntegers E) :
      v.adicCompletion E) = algebraMap E (v.adicCompletion E) (algebraMap (𝓞 E) E r) := by 
  rfl
