-- Prove2me | solution 2 for GlobalTheory.VacBridge.evI_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:45:29.951813+00:00
-- url     : https://prove2.me/submissions/3aff6caf-1d42-42a2-8b16-a615de8496ae

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_68.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumEquationsInArchimedeanDarbouxCoordinat
import Theorems.hex_f0.hex_7b.Thm_Formalism_L2_Pj_evI_mul
import Theorems.hex_62.hex_ef.Thm_PositivityTheory_RL_Der_evI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.VacBridge
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem _root_.solution (a b : AF F) : evI F (a * b) = evI F a * evI F b := by
  first
  | exact (PositivityTheory.RL.Der.evI_mul a b)
  | (intros; exact (PositivityTheory.RL.Der.evI_mul a b))
  | (apply PositivityTheory.RL.Der.evI_mul <;> first | assumption | infer_instance)
