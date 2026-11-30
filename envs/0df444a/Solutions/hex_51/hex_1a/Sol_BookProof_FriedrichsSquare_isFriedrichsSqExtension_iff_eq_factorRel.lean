-- Prove2me | solution 1 for BookProof.FriedrichsSquare.isFriedrichsSqExtension_iff_eq_factorRel
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T17:38:43.395342+00:00
-- url     : https://prove2.me/submissions/6c765d6b-eac2-40bf-affd-5aae83bd8543

-- Generated from ChapterFriedrichsSquareFactorization.lean — theorem BookProof.FriedrichsSquare.isFriedrichsSqExtension_iff_eq_factorRel
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Mathlib
import Theorems.hex_e8.hex_c8.Thm_BookProof_FriedrichsSquare_le_factorRel_of_symmetric_extension
import Theorems.hex_23.hex_4a.Thm_BookProof_FriedrichsSquare_IsFriedrichsSqExtension_symmetric
import Theorems.hex_80.hex_84.Thm_BookProof_FriedrichsSquare_adjPairs_mono
import Theorems.hex_74.hex_d0.Thm_BookProof_FriedrichsSquare_adjPairs_factorRel
import Theorems.hex_85.hex_f4.Thm_BookProof_FriedrichsSquare_fst_mem_clDom_of_mem_factorRel
import Theorems.hex_c1.hex_5a.Thm_BookProof_ClosureUniqueness_mem_factorGraph_sqOp
import Definitions.hex_a3.hex_04.Def_ChapterFriedrichsSquareFactorization
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
open BookProof.ClosureUniqueness
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneMeasurable.WeakMeasurableUnitaryGroup
open BookProof.FriedrichsSquare



open BookProof.FarisLavine BookProof.EsaClosure BookProof.ClosureUniqueness

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {D : Submodule ℂ F}

variable [CompleteSpace F]
open BookProof.FriedrichsSquare in
theorem solution [CompleteSpace F] {A : D →ₗ[ℂ] F}
    (hsym : SymmetricOn D A) {hstab : ∀ v : D, (A v : F) ∈ D} {R : Submodule ℂ (F × F)} :
    IsFriedrichsSqExtension A hstab R ↔ R = factorRel A := by
  constructor
  · intro h
    have hle : R ≤ factorRel A :=
      le_factorRel_of_symmetric_extension hsym h.extends_sq h.symmetric h.form_domain
    refine le_antisymm hle ?_
    have := adjPairs_mono hle
    rw [adjPairs_factorRel, h.selfAdjoint] at this
    exact this
  · rintro rfl
    exact ⟨fun v => mem_factorGraph_sqOp A hsym hstab v,
      fun p hp => fst_mem_clDom_of_mem_factorRel hp, adjPairs_factorRel A⟩
