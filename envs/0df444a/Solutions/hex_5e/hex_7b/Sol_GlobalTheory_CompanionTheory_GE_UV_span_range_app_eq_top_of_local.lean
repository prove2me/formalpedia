-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.UV.span_range_app_eq_top_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:22.980835+00:00
-- url     : https://prove2.me/submissions/4290d8df-f199-4437-aae1-086e913a6888

import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_95.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SpanSectionsAllAffinesOfCover
import Theorems.hex_d6.hex_58.Thm_GlobalTheory_CompanionTheory_GE_UV_subsingleton_cokernel_desc_of_span
import Theorems.hex_29.hex_cf.Thm_GlobalTheory_CompanionTheory_GE_UV_span_range_app_eq_top_of_surjective
import Theorems.hex_a7.hex_04.Thm_GlobalTheory_QCoh_isZero_iff_affineCover
import Theorems.hex_16.hex_75.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_biproduct
import Theorems.hex_72.hex_be.Thm_GroundTheory_Arith_SchemeCoh_surjective_app_of_epi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.UV
namespace GlobalTheory.CompanionTheory.GE.UV
theorem _root_.solution : ∀ {X : AlgebraicGeometry.Scheme.{0}} {ι : Type} [Finite ι]
    {F : ι → X.Modules} {G : X.Modules}, (∀ i, (F i).IsQuasicoherent) → G.IsQuasicoherent →
    ∀ (φ : ∀ i, F i ⟶ G), (∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
      Submodule.span Γ(X, U) (⋃ i, Set.range ((φ i).app U)) = ⊤) →
    ∀ (U : X.affineOpens), Submodule.span Γ(X, U) (⋃ i, Set.range ((φ i).app U)) = ⊤ := by
  intro X ι _ F G hF hG φ hloc U
  classical
  haveI := Fintype.ofFinite ι
  haveI := hF
  haveI := hG
  haveI : (biproduct F).IsQuasicoherent := GroundTheory.Arith.SchemeCoh.isQuasicoherent_biproduct F
  choose W hxW hW using hloc
  have hcov : TopologicalSpace.IsOpenCover (fun x : X => (W x : X.Opens)) := by
    refine eq_top_iff.2 fun x _ => ?_
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨x, hxW x⟩
  have hzero : IsZero (cokernel (biproduct.desc φ)) :=
    (GlobalTheory.QCoh.isZero_iff_affineCover (fun x : X => (W x : X.Opens)) hcov (fun x => (W x).2)).2
      fun x => subsingleton_cokernel_desc_of_span φ (W x).2 (hW x)
  haveI : Epi (biproduct.desc φ) := Preadditive.epi_of_isZero_cokernel _ hzero
  exact span_range_app_eq_top_of_surjective φ U
    (GlobalTheory.QCoh.surjective_app_of_epi (biproduct.desc φ) U.2)
end GlobalTheory.CompanionTheory.GE.UV
