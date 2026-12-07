-- Prove2me | solution 2 for Formalism.LT.FrobP.map_liftO
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:50:13.426581+00:00
-- url     : https://prove2.me/submissions/6c011837-1b7f-4c31-bd39-fe325002ec57

import Definitions.hex_53.hex_1c.Def_Formalism_TorsionNormIteration_InvIntegralOfClass
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u v
open Formalism Formalism.LT Formalism.LT.FrobP
open Formalism.G
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
theorem solution {ι : Type v} (A : MvPowerSeries ι K) (hA : IntegralMv A) :
    MvPowerSeries.map (unitBall K).subtype (liftO A hA) = A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
