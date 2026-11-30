-- Prove2me | solution 1 for GlobalTheory.HilbAff.ker_kappa_xI_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:18:34.891577+00:00
-- url     : https://prove2.me/submissions/06128a91-bbc3-4372-a7d9-0514c15bd754

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_35.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionTensorPullbackRingHomBijectiveStatement
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafComapIdealAffineOpenOfIsAffineStatement
import Definitions.hex_fb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertIdealSheafOfQuotientIdealTopStatement
import Definitions.hex_ef.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertBaseChangeAppLECompSpecTensorStatement
import Definitions.hex_80.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAffineHilbertTensorPullbackEqMap
import Theorems.hex_4d.hex_f3.Thm_GlobalTheory_HilbAff_ker_kappa_eq
import Theorems.hex_fd.hex_aa.Thm_GlobalTheory_HilbAff_secAlg_comp
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_T_affineHilbertBaseChange_appLE_comp_specTensor
import Theorems.hex_25.hex_45.Thm_GlobalTheory_T_affineHilbertIdealSheafOfQuotient_ideal_top
import Theorems.hex_27.hex_e7.Thm_GlobalTheory_T_idealSheaf_comap_ideal_affineOpen_of_isAffine
import Theorems.hex_13.hex_39.Thm_GlobalTheory_T_sectionTensorPullbackRingHom_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbAff
namespace GlobalTheory.HilbAff
theorem _root_.solution : ∀ (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (J : Ideal (C ⊗[A] B)) (Z : Scheme.{0}) (h : Z ⟶ Spec (CommRingCat.of C)) (U : Z.affineOpens), letI := (GlobalTheory.HilbAff.secAlg A (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).toAlgebra; ∃ φ : C →ₐ[A] Γ(Z, U), φ.toRingHom = GlobalTheory.HilbAff.secAlg C h U ∧ RingHom.ker (GlobalTheory.HilbAff.kappa A B (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) ((GlobalTheory.HilbAff.xI A B C J).comap (GlobalTheory.HilbAff.bc A B (Spec.map (CommRingCat.ofHom (algebraMap A C))) h)) U) = J.map (Algebra.TensorProduct.map φ (AlgHom.id A B)) := by
  intro A B C _ _ _ _ _ J Z h U
  letI := (secAlg A (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U).toAlgebra
  let φ : C →ₐ[A] Γ(Z, U) :=
    { toRingHom := secAlg C h U
      commutes' := fun a => by
        show secAlg C h U (algebraMap A C a) = secAlg A (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C))) U a
        rw [secAlg_comp]; rfl }
  refine ⟨φ, rfl, ?_⟩
  haveI : IsAffineHom (pullback.snd (str A B) (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)))) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
  have hW : IsAffineOpen ((pullback.snd (str A B) (h ≫ Spec.map (CommRingCat.ofHom (algebraMap A C)))) ⁻¹ᵁ (U : Z.Opens)) :=
    U.2.preimage _
  have hk := Scheme.IdealSheafData.ker_subschemeι_app
    ((xI A B C J).comap (bc A B (Spec.map (CommRingCat.ofHom (algebraMap A C))) h)) ⟨_, hW⟩
  rw [ker_kappa_eq]
  erw [hk]
  rw [GlobalTheory.T.idealSheaf_comap_ideal_affineOpen_of_isAffine, GlobalTheory.T.affineHilbertIdealSheafOfQuotient_ideal_top, Ideal.map_map, GlobalTheory.T.affineHilbertBaseChange_appLE_comp_specTensor A B C Z h U φ rfl, ← Ideal.map_map,
    Ideal.comap_map_of_bijective _ (GlobalTheory.T.sectionTensorPullbackRingHom_bijective A B _ U)]
  rfl
end GlobalTheory.HilbAff
