-- Prove2me | solution 1 for GlobalTheory.FlagMeas.LeviCompact.continuous_hs_uMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:32:35.515668+00:00
-- url     : https://prove2.me/submissions/4bf0b942-318d-4c36-8eee-a6d629d03531

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_b4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallBallAsymptoticsPiWeightedStatement
import Definitions.hex_83.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalFrameOfFlagStatement
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompleteIsotropicFrameSignatureEigenvectorsStatement
import Definitions.hex_e2.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBlockDiagUnitaryProductHomStatement
import Definitions.hex_b8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemMaxCompactInterLeviIffFrameStatement
import Definitions.hex_23.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeMaximalCompactInterIsotropicFlagLevi
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.LeviCompact
namespace GlobalTheory.FlagMeas.LeviCompact
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) :
    Continuous fun g : Formalism.REAL.UJ ε => Formalism.REAL.hs (uMat g - 1) := by
  have hc : Continuous fun g : Formalism.REAL.UJ ε => uMat g :=
    Units.continuous_val.comp continuous_subtype_val
  unfold Formalism.REAL.hs
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
  exact ((continuous_apply k).comp ((continuous_apply i).comp (hc.sub continuous_const))).norm.pow 2
end GlobalTheory.FlagMeas.LeviCompact
