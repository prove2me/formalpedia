-- Prove2me | solution 2 for GlobalTheory.RelPtLift.loUni_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:48:31.790395+00:00
-- url     : https://prove2.me/submissions/f31f3038-ebab-42f2-a427-cbfd1868ab78

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBCovN
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_84.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointTermAndLiftSameRealDoubleCoset
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_aa.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLoUniMul
import Definitions.hex_58.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UpUniMul
import Definitions.hex_f4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelevantTermHasRealRelativePoint
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_84.hex_12.Thm_GlobalTheory_LowerUnipotentMul_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_10.hex_13.Thm_PI_CMT_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_6e.hex_90.Thm_UpperTheory_Reformulated_B_ExistsCoprimeMulDvdPow_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LocWSOf Formalism.L2.SG.LoopTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RelPtLift
variable {R : Type*} [CommRing R] {n : ℕ}
namespace GlobalTheory.RelPtLift
theorem _root_.solution {l l' : Matrix (Fin n) (Fin n) R} (h : IsLoUni l) (h' : IsLoUni l') : IsLoUni (l * l') := by
  first
  | exact @_root_.GlobalTheory.LowerUnipotentMul.main
  | exact _root_.GlobalTheory.LowerUnipotentMul.main
  | (apply _root_.GlobalTheory.LowerUnipotentMul.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.LowerUnipotentMul.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.LowerUnipotentMul.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.LowerUnipotentMul.main ..)
end GlobalTheory.RelPtLift
