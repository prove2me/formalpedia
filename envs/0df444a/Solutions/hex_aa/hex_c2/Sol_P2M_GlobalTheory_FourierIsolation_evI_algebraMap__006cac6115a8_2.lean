-- Prove2me | solution 2 for P2M_GlobalTheory_FourierIsolation_evI_algebraMap__006cac6115a8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:10:59.538854+00:00
-- url     : https://prove2.me/submissions/a04961bd-0a31-466d-b0a9-ec3ce88e417e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_cc.Thm_PositivityTheory_ThKF0_LatSum_evI_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FourierIsolation
variable {F : Type} [Field F] [NumberField F]
theorem _root_.solution (x : F) : evI F (algebraMap F (AF F) x) = mixedEmbedding F x := by
  first
  | exact (PositivityTheory.ThKF0.LatSum.evI_algebraMap F x)
  | (intros; exact (PositivityTheory.ThKF0.LatSum.evI_algebraMap F x))
  | (apply PositivityTheory.ThKF0.LatSum.evI_algebraMap <;> first | assumption | infer_instance)
