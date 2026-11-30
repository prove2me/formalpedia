-- Prove2me | solution 1 for GlobalTheory.TorLoc.exists_locus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:01:43.734633+00:00
-- url     : https://prove2.me/submissions/1e6488a0-0628-40d6-a05d-7d0d5bf41f09

import Mathlib
import Definitions.hex_01.hex_c8.Def_Formalism_UnipotentAdelicQuotients_ClassNumberFinite
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_16.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TC
import Definitions.hex_74.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialZeroLocusCoordinates
import Theorems.hex_89.hex_7f.Thm_GlobalTheory_TorLoc_blkU_phi
import Theorems.hex_22.hex_91.Thm_GlobalTheory_TorLoc_phi_fst
import Theorems.hex_23.hex_7f.Thm_GlobalTheory_TorLoc_phi_snd
import Theorems.hex_12.hex_f0.Thm_GlobalTheory_TorLoc_continuous_phi
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorLoc
namespace GlobalTheory.TorLoc
theorem _root_.solution :
    ∀ (D : Type) [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (σ : D →+* Dᵐᵒᵖ) (β y : D),
  ∃ (N : ℕ) (S : Set (MvPolynomial (Fin N × Fin N) ℚ)) (hS : HeckeCharacterZeroLocus.IsGroupLocus S)
    (φ : ∀ (R : Type) [CommRing R] [Algebra ℚ R], HeckeCharacterZeroLocus.locusSubgroup S hS R →* (R ⊗[ℚ] D)ˣ × Rˣ),
    (∀ (R : Type) [CommRing R] [Algebra ℚ R], Function.Injective (φ R) ∧
      ∀ z : (R ⊗[ℚ] D)ˣ × Rˣ, GlobalTheory.TorCls.TC D σ β y R z ↔ z ∈ Set.range (φ R)) ∧
    (∀ (R R' : Type) [CommRing R] [Algebra ℚ R] [CommRing R'] [Algebra ℚ R'] (f : R →ₐ[ℚ] R')
      (g : HeckeCharacterZeroLocus.locusSubgroup S hS R) (g' : HeckeCharacterZeroLocus.locusSubgroup S hS R'),
      (g' : GL (Fin N) R') = Units.map (f.toRingHom.mapMatrix : Matrix (Fin N) (Fin N) R →+* Matrix (Fin N) (Fin N) R').toMonoidHom (g : GL (Fin N) R) →
      φ R' g' = (Units.map (Algebra.TensorProduct.map f (AlgHom.id ℚ D)).toRingHom.toMonoidHom (φ R g).1,
        Units.map f.toRingHom.toMonoidHom (φ R g).2)) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R],
      letI : TopologicalSpace (R ⊗[ℚ] D) := moduleTopology R (R ⊗[ℚ] D)
      Continuous (φ R)) := by
  intro D _ _ _ σ β y
  refine ⟨Module.finrank ℚ D + 1, locusSet D σ β y, isGroupLocus σ β y, fun R _ _ => phi σ β y R, ?_, ?_, ?_⟩
  · intro R _ _
    refine ⟨?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
    · intro g h hgh
      apply Subtype.ext
      rw [← blkU_phi σ β y R g, ← blkU_phi σ β y R h]
      exact congrArg _ hgh
    · refine ⟨psi σ β y R ⟨z, hz⟩, ?_⟩
      exact congrArg Subtype.val
        ((MulEquiv.ofBijective (psi σ β y R) (psi_bijective σ β y R)).symm_apply_apply ⟨z, hz⟩)
    · rintro ⟨g, rfl⟩
      exact ((MulEquiv.ofBijective (psi σ β y R) (psi_bijective σ β y R)).symm g).2
  · intro R R' _ _ _ _ f g g' hg
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · have h1 := phi_fst σ β y R' g'
      rw [hg] at h1
      refine h1.trans ((coordA_map f _).trans ?_)
      exact congrArg _ (phi_fst σ β y R g).symm
    · have h1 := phi_snd σ β y R' g'
      rw [hg] at h1
      refine h1.trans ((coordC_map f _).trans ?_)
      exact congrArg _ (phi_snd σ β y R g).symm
  · intro R _ _ _ _
    letI : TopologicalSpace (R ⊗[ℚ] D) := moduleTopology R (R ⊗[ℚ] D)
    haveI : IsModuleTopology R (R ⊗[ℚ] D) := ⟨rfl⟩
    exact continuous_phi σ β y R
end GlobalTheory.TorLoc
