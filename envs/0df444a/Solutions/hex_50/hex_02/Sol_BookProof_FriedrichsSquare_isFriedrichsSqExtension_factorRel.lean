-- Prove2me | solution 1 for BookProof.FriedrichsSquare.isFriedrichsSqExtension_factorRel
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-08T07:28:36.951882+00:00
-- url     : https://prove2.me/submissions/d44879d1-c3fc-48d2-8c88-f7f095340046

-- Generated from ChapterFriedrichsSquareFactorization.lean — solution of BookProof.FriedrichsSquare.isFriedrichsSqExtension_factorRel
import Mathlib
import Definitions.hex_a3.hex_04.Def_ChapterFriedrichsSquareFactorization
import Theorems.hex_85.hex_f4.Thm_BookProof_FriedrichsSquare_fst_mem_clDom_of_mem_factorRel
import Theorems.hex_74.hex_d0.Thm_BookProof_FriedrichsSquare_adjPairs_factorRel
import Theorems.hex_c1.hex_5a.Thm_BookProof_ClosureUniqueness_mem_factorGraph_sqOp
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
open BookProof.FriedrichsSquare




open BookProof.FarisLavine BookProof.EsaClosure BookProof.ClosureUniqueness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}
variable [CompleteSpace F]

set_option maxHeartbeats 1000000 in
theorem solution [CompleteSpace F] (A : D →ₗ[ℂ] F)
    (hsym : SymmetricOn D A) (hstab : ∀ v : D, (A v : F) ∈ D) :
    IsFriedrichsSqExtension A hstab (factorRel A) where
  extends_sq v := mem_factorGraph_sqOp A hsym hstab v
  form_domain _ hp := fst_mem_clDom_of_mem_factorRel hp
  selfAdjoint := adjPairs_factorRel A
