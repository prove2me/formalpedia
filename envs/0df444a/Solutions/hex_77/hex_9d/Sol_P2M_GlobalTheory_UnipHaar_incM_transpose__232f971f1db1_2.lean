-- Prove2me | solution 2 for P2M_GlobalTheory_UnipHaar_incM_transpose__232f971f1db1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:12:30.799782+00:00
-- url     : https://prove2.me/submissions/badc5861-bd7a-4daf-a2fe-0437a0c06699

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointInvolution
import Theorems.hex_e6.hex_36.Thm_GlobalTheory_MixedLagrX_incM_transpose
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) E) : incM F Aᵀ = (incM F A)ᵀ := by
  first
  | exact (GlobalTheory.MixedLagrX.incM_transpose A)
  | (intros; exact (GlobalTheory.MixedLagrX.incM_transpose A))
  | (apply GlobalTheory.MixedLagrX.incM_transpose <;> first | assumption | infer_instance)
