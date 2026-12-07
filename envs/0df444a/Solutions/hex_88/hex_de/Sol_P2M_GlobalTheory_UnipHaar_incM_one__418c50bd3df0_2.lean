-- Prove2me | solution 2 for P2M_GlobalTheory_UnipHaar_incM_one__418c50bd3df0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T22:30:46.684192+00:00
-- url     : https://prove2.me/submissions/0c4f9f35-f8b6-4462-af13-9148ce0d975f

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointInvolution
import Theorems.hex_ee.hex_60.Thm_GlobalTheory_ThK_Check_incM_one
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
theorem _root_.solution {n : ℕ} : incM F (1 : Matrix (Fin n) (Fin n) E) = 1 := by
  first
  | exact GlobalTheory.ThK.Check.incM_one
  | (intros; exact GlobalTheory.ThK.Check.incM_one)
  | (apply GlobalTheory.ThK.Check.incM_one <;> first | assumption | infer_instance)
