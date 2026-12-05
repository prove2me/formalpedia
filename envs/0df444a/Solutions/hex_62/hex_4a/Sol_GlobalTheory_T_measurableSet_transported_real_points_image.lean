-- Prove2me | solution 1 for GlobalTheory.T.measurableSet_transported_real_points_image
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:34:18.907147+00:00
-- url     : https://prove2.me/submissions/1b4484b4-df4a-4126-875d-6ab25457bb48

import Mathlib
import Definitions.hex_b1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetTransportedRealPointsImage
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_d4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetTransportedRealPointsImageStatement
import Theorems.hex_47.hex_43.Thm_GlobalTheory_CovDom_measurableSet_Gm_trX_image
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (X : HidaSetting D) (θ : ℝ) (C : Choice X θ) (S : Set X.B.I.Ginf), MeasurableSet S → MeasurableSet (Gm D '' (trX X C '' S)) := by
  first | exact @GlobalTheory.CovDom.measurableSet_Gm_trX_image | exact GlobalTheory.CovDom.measurableSet_Gm_trX_image | (intros; apply GlobalTheory.CovDom.measurableSet_Gm_trX_image <;> assumption)
