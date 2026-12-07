-- Prove2me | solution 1 for GlobalTheory.T.affine_vector_bundle_section_separation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:27:51.900365+00:00
-- url     : https://prove2.me/submissions/02301dcb-f06d-43d6-9bf0-9fec0a3fbcdc

import Mathlib
import Definitions.hex_df.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineVectorBundleSectionSeparation
import Mathlib
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_a6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineVectorBundleSectionSeparationStatement
import Theorems.hex_02.hex_32.Thm_GlobalTheory_VB_eq_zero_of_forall_hom_app_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsAffine X] (F : X.Modules) (r : ℕ), GlobalTheory.VB.IsVB F r →
    ∀ z : Γ(F, ⊤), (∀ L : F ⟶ GlobalTheory.structureModule X, L.app ⊤ z = 0) → z = 0 := by
  first | exact @GlobalTheory.VB.eq_zero_of_forall_hom_app_eq_zero | exact GlobalTheory.VB.eq_zero_of_forall_hom_app_eq_zero | (intros; apply GlobalTheory.VB.eq_zero_of_forall_hom_app_eq_zero <;> assumption)
end _root_.GlobalTheory.T
