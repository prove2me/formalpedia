-- Prove2me | solution 2 for GlobalTheory.UnipHaar.continuous_cA
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:54:55.789831+00:00
-- url     : https://prove2.me/submissions/57d97c39-784b-4813-a577-0ec151aee67e

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_c7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointInvolution
import Theorems.hex_90.hex_3a.Thm_GlobalTheory_LeviModulus_continuous_cA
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
theorem _root_.solution (σ : E →ₐ[F] E) : Continuous (cA σ) := by
  first
  | exact GlobalTheory.LeviModulus.continuous_cA
  | (intros; exact GlobalTheory.LeviModulus.continuous_cA)
  | (apply GlobalTheory.LeviModulus.continuous_cA <;> first | assumption | infer_instance)
