-- Prove2me | solution 1 for Formalism.MainNotions.J.periodBound_at_level_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:31:18.125166+00:00
-- url     : https://prove2.me/submissions/27b9b01e-259f-476e-bb1c-eadb2802f4d9

import Definitions.hex_db.hex_c0.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLl
import Definitions.hex_5d.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLm
import Definitions.hex_54.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_WachTwistLocalTheory
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_1f.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLs
import Theorems.hex_89.hex_22.Thm_Formalism_MainNotions_J_levelColumn_of_sharp_twisted
import Theorems.hex_92.hex_f1.Thm_Formalism_MainNotions_J_level_primes_ne_type_primes
import Theorems.hex_e4.hex_57.Thm_Formalism_MainNotions_J_ETDef_of
import Theorems.hex_70.hex_e8.Thm_Formalism_MainNotions_J_periodBound_at_level_of_twisted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeightDegreeSizes
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution {Dx : DivX D} {T : TwForms D} {X : ErrX D} {K : Formalism.MainNotions.G.Consts} {c : ErrC} (P : ParameterChoice' D L)
    (hD : DGamDef D) (hF : L.FDef) (hE : L.EDef X K c) (hN : NuAtTDef D L) (hG : LevelPrimeCoprimeStabiliser D) (hp : PeriodClassSumWeyl D)
    (h6T : TwistedChainIntegral D T) (hpT : TwistedPeriodIntegral D Dx T) (h5 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion5Sharp D u)
    (h5T : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.TupleChainSharpColumnValuation Dx T u) (h6 : ∀ u, Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 D u) : PeriodBoundAtLevelPrime D L :=
  periodBound_at_level_of_twisted hD (ETDef_of P hF hE (level_primes_ne_type_primes D)) hN hG hp h6T hpT (levelColumn_of_sharp_twisted h5T) h5 h6
end Formalism.MainNotions.J
