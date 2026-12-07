-- Prove2me | solution 2 for P2M_GlobalTheory_FourierIsolation_evI_realAd_mul__53070fde03f2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:11:39.090525+00:00
-- url     : https://prove2.me/submissions/bd78f9e6-082d-4955-b0b0-94732e36a64b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_8b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierCoeffZeroOfVanishing
import Theorems.hex_04.hex_3e.Thm_GlobalTheory_ArchSch_lagL_evI_realAd_mul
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
theorem _root_.solution (t : ℝ) (c : AF F) : evI F (realAd F t * c) = t • evI F c := by
  first
  | exact (GlobalTheory.ArchSch.lagL_evI_realAd_mul t c)
  | (intros; exact (GlobalTheory.ArchSch.lagL_evI_realAd_mul t c))
  | (apply GlobalTheory.ArchSch.lagL_evI_realAd_mul <;> first | assumption | infer_instance)
