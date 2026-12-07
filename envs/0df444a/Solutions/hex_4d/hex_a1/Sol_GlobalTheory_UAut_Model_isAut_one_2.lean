-- Prove2me | solution 2 for GlobalTheory.UAut.Model.isAut_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:03:31.893214+00:00
-- url     : https://prove2.me/submissions/36964423-961b-4561-8c60-5d438272fbeb

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Theorems.hex_80.hex_7e.Thm_GlobalTheory_UAut_isAut_const
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ContDiff
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.Model
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem _root_.solution (K : Subgroup (GAd σ J)) : IsAut σ J K fun _ => 1 := by
  first
  | exact (GlobalTheory.UAut.isAut_const K 1)
  | (intros; exact (GlobalTheory.UAut.isAut_const K 1))
  | (apply GlobalTheory.UAut.isAut_const <;> first | assumption | infer_instance)
