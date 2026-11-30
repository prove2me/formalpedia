-- Prove2me | solution 1 for GlobalTheory.ColFilt.isColumns_terms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:20:00.416169+00:00
-- url     : https://prove2.me/submissions/84da5177-3877-40e8-9673-76661415ea01

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveTotalOfColumns
import Theorems.hex_6e.hex_3f.Thm_P2M_GlobalTheory_ColFilt__Term_zero_ec43401aa586
import Theorems.hex_d9.hex_89.Thm_P2M_GlobalTheory_ColFilt_eq_zero_of__Term_556617533bba
import Theorems.hex_a6.hex_35.Thm_P2M_GlobalTheory_ColFilt__Term_ne_1dd560f21f78

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.ColFilt
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {K : CochainComplex C ℤ} {Col : ℤ → CochainComplex C ℤ} (ι : ∀ p k t, p + k = t → ((Col p).X k ⟶ K.X t))
  (I : CochainComplex C ℤ)
variable {ι}
variable (ι) {J : Type*} (Ij : J → CochainComplex C ℤ) (e : J → ℤ)
variable {ι}
variable [HasZeroObject C]
namespace GlobalTheory.ColFilt
theorem _root_.solution (L : CochainComplex C ℤ) [L.IsStrictlyLE 0] :
    IsColumns L (fun p => (CochainComplex.singleFunctor C 0).obj (L.X p)) (ιTerm L) where
  ext t Y f hf := by
    have := hf t 0 (add_zero t)
    exact eq_zero_of_ιTerm this
  desc p k t h Y g := by
    by_cases hk : k = 0
    · subst hk
      obtain rfl : t = p := by omega
      refine ⟨(HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (L.X t)).inv ≫ g, ?_, fun c l h' hc => ?_⟩
      · rw [ιTerm_zero]; exact Iso.hom_inv_id_assoc _ _
      · rw [ιTerm_ne _ _ _ _ _ (by omega), zero_comp]
    · exact ⟨0, (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (L.X p) k hk).eq_of_src _ _,
        fun _ _ _ _ => comp_zero⟩
  diff p k t k' t' h h' hk Y f hf := by
    have h1 : ((CochainComplex.singleFunctor C 0).obj (L.X p)).d k k' = 0 := rfl
    rw [h1, zero_comp, smul_zero]
    by_cases hk0 : k = 0
    · have := hf t' 0 (add_zero t') (by omega)
      rw [eq_zero_of_ιTerm this, comp_zero, comp_zero]
    · rw [ιTerm_ne _ _ _ _ _ hk0, zero_comp]
  isZero p k h := by
    by_cases hk : k = 0
    · exact (L.isZero_of_isStrictlyLE 0 p (by omega)).of_iso
        (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 (L.X p) k hk)
    · exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (L.X p) k hk
end GlobalTheory.ColFilt
