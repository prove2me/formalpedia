-- Prove2me | solution 2 for GlobalTheory.LeviK.incM_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T01:16:30.678669+00:00
-- url     : https://prove2.me/submissions/1bbae708-11ff-465d-9758-cdaa0dbee84d

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_13.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviMaximalCompactExists
import Theorems.hex_fb.hex_32.Thm_GlobalTheory_MixedLagrX_incM_one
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.LeviK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
theorem _root_.solution {a : ℕ} : incM F (1 : Matrix (Fin a) (Fin a) E) = 1 := by
  first
  | exact GlobalTheory.MixedLagrX.incM_one
  | (intros; exact GlobalTheory.MixedLagrX.incM_one)
  | (apply GlobalTheory.MixedLagrX.incM_one <;> first | assumption | infer_instance)
