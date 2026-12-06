-- Prove2me | solution 1 for CompanionTheory.Groth.GrothendieckSingleMultiplication.jhMult_mul_jm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:00:19.180791+00:00
-- url     : https://prove2.me/submissions/3fae264c-7d7e-4057-bc4c-1a3eea102055

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Mathlib
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_32.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalSegmentsReverseOrderedStatement
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCanonicalSegmentOrderStatement
import Definitions.hex_30.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquivStatement
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_e6.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalProductEquivMultiplicityOneStatement
import Definitions.hex_ff.hex_6d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_JacquetMultiplicityPosImports
import Definitions.hex_fb.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityOfEquivStatement
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_af.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InSupportOfIsSubquotient
import Definitions.hex_6e.hex_54.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_MultOne
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_d3.hex_9b.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_add_le
import Theorems.hex_f4.hex_78.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_mul_le_of_steps
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm
import Theorems.hex_bd.hex_98.Thm_GlobalTheory_JacquetExact_jacMap_injective
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_JacquetExact_jacMap_surjective
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_59.hex_aa.Thm_GlobalTheory_T_jacquet_multiplicity_of_equiv
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M Zc.Cos
set_option synthInstance.maxHeartbeats 400000
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open CompanionTheory.Groth.GrothendieckSingleMultiplication
namespace CompanionTheory.Groth.GrothendieckSingleMultiplication
theorem _root_.solution {g N : ℕ} (z : Fin g → IrrGL k) (hz : ∑ b, (z b).1 = N) {V W : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GL (Fin N) k) V)
    (τ : Representation ℂ (GL (Fin N) k) W) (hπ : IsSmooth π) :
    jhMult τ π * jm z hz τ ≤ jm z hz π := by
  have hadd : ∀ S T : Subrepresentation π, T ≤ S →
      jm z hz T.toRepresentation + jm z hz (subQuot S T) ≤ jm z hz S.toRepresentation := by
    intro S T h
    let ι : T.toRepresentation.IntertwiningMap S.toRepresentation := ⟨Submodule.inclusion h, fun _ => rfl⟩
    let p : S.toRepresentation.IntertwiningMap (subQuot S T) := ⟨Submodule.mkQ _, fun _ => rfl⟩
    have hS : IsSmooth S.toRepresentation :=
      (IsSubquotient.of_injective (⟨S.toSubmodule.subtype, fun _ => rfl⟩ :
        S.toRepresentation.IntertwiningMap π) Subtype.val_injective).isSmooth hπ
    refine GlobalTheory.CompanionTheory.CsStages.jhMult_add_le (jacMap _ ι) (jacMap _ p)
      (GlobalTheory.JacquetExact.jacMap_injective _ hS ι (Submodule.inclusion_injective h))
      (GlobalTheory.JacquetExact.jacMap_surjective _ p (Submodule.Quotient.mk_surjective _)) fun u => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    have : p (ι v) = 0 := (Submodule.Quotient.mk_eq_zero _).2 v.2
    show Submodule.Quotient.mk (p (ι v)) = 0
    rw [this]
    rfl
  have h := GlobalTheory.CompanionTheory.CsStages.jhMult_mul_le_of_steps τ π (fun S => jm z hz S.toRepresentation) (jm z hz τ)
    (fun S T h => le_trans le_self_add (hadd S T h))
    (fun S T h ⟨φ⟩ => by
      have := hadd S T h
      rwa [GlobalTheory.T.jacquet_multiplicity_of_equiv z hz _ _ ⟨φ⟩] at this)
  rwa [GlobalTheory.T.jacquet_multiplicity_of_equiv z hz _ _ ⟨topEquiv π⟩] at h
end CompanionTheory.Groth.GrothendieckSingleMultiplication
