-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.StdGoodAd.re_mem_kGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:54:01.85153+00:00
-- url     : https://prove2.me/submissions/28a1d6c7-359e-435e-bdec-5d4859c16e1e

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
import Theorems.hex_d7.hex_0a.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_kGL_iff
import Theorems.hex_e0.hex_30.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_val
import Theorems.hex_43.hex_db.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.StdGoodAd
theorem _root_.solution {E : Type} [Field E] (A : Ad E R) (e : ι ≃ κ) {g : GL ι R}
    (hg : g ∈ A.kGL ι) : re R e g ∈ A.kGL κ := by
  rw [mem_kGL_iff] at hg ⊢
  refine ⟨fun r c => ⟨?_, ?_⟩, fun w => ?_⟩
  · rw [re_val]; exact (hg.1 _ _).1
  · rw [re_inv_val]; exact (hg.1 _ _).2
  · have h := hg.2 w
    rw [mem_unitaryGroup_iff] at h ⊢
    have e1 : ((re R e g : GL κ R) : Matrix κ κ R).map (A.φ w) =
        ((g : Matrix ι ι R).map (A.φ w)).submatrix e.symm e.symm := rfl
    rw [e1, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, h, Matrix.submatrix_one_equiv]
end GlobalTheory.CompanionTheory.StdGoodAd
