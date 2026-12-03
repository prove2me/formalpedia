-- Prove2me | solution 1 for GroundTheory.Automorphic.isCongr_of_det_eq_mul_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:17:30.036122+00:00
-- url     : https://prove2.me/submissions/10ef8bee-95fd-421a-94ba-bcb8df9ae857

import Mathlib
import Definitions.hex_01.hex_e8.Def_GroundTheory_AutomorphicForms_HermitianHasse
import Definitions.hex_49.hex_8c.Def_GroundTheory_AutomorphicForms_HermitianClassification
import Definitions.hex_a1.hex_a6.Def_GroundTheory_AutomorphicForms_HermitianExistenceLocal
import Theorems.hex_95.hex_73.Thm_GroundTheory_Automorphic_gram_ofGram
import Theorems.hex_00.hex_1f.Thm_GroundTheory_Automorphic_isCongr_ofGram_iff
import Theorems.hex_a3.hex_4c.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_disc_eq
import Theorems.hex_73.hex_65.Thm_GroundTheory_Automorphic_HermitianForm_algebraMap_detUnit
import Theorems.hex_6c.hex_04.Thm_GroundTheory_Automorphic_HermitianForm_disc_eq
import Theorems.hex_1f.hex_45.Thm_GroundTheory_Automorphic_HermitianForm_isometric_iff
import Theorems.hex_38.hex_86.Thm_GroundTheory_Automorphic_mem_range_normUnits_iff
import Theorems.hex_4a.hex_24.Thm_GroundTheory_Automorphic_mul_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Module Matrix
variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field A] [Algebra F A] [Algebra.IsQuadraticExtension F A] [Algebra.IsSeparable F A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Automorphic
theorem _root_.solution {H H' : Matrix ι ι A} (hH : IsHermitianFor (conjHom F A) H)
    (hu : IsUnit H.det) (hH' : IsHermitianFor (conjHom F A) H') (hu' : IsUnit H'.det) {z : A}
    (hz : H'.det = H.det * (conj F A z * z)) : IsCongr (conjHom F A) H H' := by
  set h := HermitianForm.ofGram H hH hu
  set h' := HermitianForm.ofGram H' hH' hu'
  have hd : h.disc = h'.disc := by
    rw [h.disc_eq (Pi.basisFun A ι), h'.disc_eq (Pi.basisFun A ι), QuotientGroup.eq,
      mem_range_normUnits_iff]
    refine ⟨z, ?_⟩
    apply (algebraMap F A).injective
    rw [← mul_conj, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀,
      HermitianForm.algebraMap_detUnit, HermitianForm.algebraMap_detUnit, gram_ofGram,
      gram_ofGram, hz]
    have := hu.ne_zero
    field_simp
  have hI := (HermitianForm.isometric_iff h h').2 ⟨rfl, hd⟩
  exact (isCongr_ofGram_iff H H' hH hu hH' hu').1 hI
end GroundTheory.Automorphic
