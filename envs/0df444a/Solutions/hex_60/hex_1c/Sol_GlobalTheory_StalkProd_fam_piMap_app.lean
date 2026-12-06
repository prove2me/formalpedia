-- Prove2me | solution 1 for GlobalTheory.StalkProd.fam_piMap_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:21:58.957487+00:00
-- url     : https://prove2.me/submissions/ff4ec9c1-c4e8-47ea-b1ec-850c2445850e

import Mathlib
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoFromNormalization
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_ac.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromPullbackPiMapStalkLift
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.StalkProd
variable {X : Scheme.{u}}
variable (E : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module (X.presheaf.stalk x) (E x)]
variable {E}
variable {E' : X → Type u} [∀ x, AddCommGroup (E' x)] [∀ x, Module (X.presheaf.stalk x) (E' x)]
namespace GlobalTheory.StalkProd
theorem _root_.solution (L : ∀ x, E x →ₗ[X.presheaf.stalk x] E' x) {U : X.Opens}
    (s : Γ(pi E, U)) (x : U) : fam ((piMap L).app U s) x = L x.1 (fam s x) := rfl
end GlobalTheory.StalkProd
