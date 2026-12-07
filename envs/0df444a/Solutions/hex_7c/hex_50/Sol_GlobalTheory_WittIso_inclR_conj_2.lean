-- Prove2me | solution 2 for GlobalTheory.WittIso.inclR_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:13:47.283296+00:00
-- url     : https://prove2.me/submissions/de2aa310-b463-48da-882b-18eb08bf76b8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicVectorTranslation
import Theorems.hex_83.hex_76.Thm_GlobalTheory_ThK_UnipMat_cA_inclR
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
open GlobalTheory GlobalTheory.WittIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
theorem _root_.solution (e : E) : cA σ (inclR (F := F) (AF F) e) = inclR (F := F) (AF F) (σ e) := by
  first
  | exact (GlobalTheory.ThK.UnipMat.cA_inclR σ e)
  | (intros; exact (GlobalTheory.ThK.UnipMat.cA_inclR σ e))
  | (apply GlobalTheory.ThK.UnipMat.cA_inclR <;> first | assumption | infer_instance)
