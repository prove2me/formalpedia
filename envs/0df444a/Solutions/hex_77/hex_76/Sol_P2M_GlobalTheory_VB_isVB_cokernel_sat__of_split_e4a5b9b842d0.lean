-- Prove2me | solution 1 for P2M_GlobalTheory_VB_isVB_cokernel_sat__of_split_e4a5b9b842d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:44:47.346689+00:00
-- url     : https://prove2.me/submissions/d8abbb1a-207a-48fb-8492-d7d4e6f23bb3

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Definitions.hex_92.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SaturatedCokernelVectorBundle
import Theorems.hex_46.hex_af.Thm_GlobalTheory_VB_projective_of_retraction_of_smul_mem
import Theorems.hex_b9.hex_a0.Thm_P2M_GlobalTheory_VB_exists_smul_mem_of_mem_range_sat__6a092c023d35
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_63.hex_f3.Thm_GlobalTheory_QCoh_exact_iff_stalkLinear
import Theorems.hex_da.hex_5a.Thm_GlobalTheory_QCoh_stalkLinear_surjective
import Theorems.hex_db.hex_65.Thm_GlobalTheory_Retract_exists_affine
import Theorems.hex_da.hex_84.Thm_GlobalTheory_VB_IsTorsionFree_isTorsionFree_stalk
import Theorems.hex_eb.hex_cc.Thm_GlobalTheory_VB_IsVB_exists_affine
import Theorems.hex_48.hex_3e.Thm_GlobalTheory_VB_IsVB_isFiniteQC
import Theorems.hex_b5.hex_a5.Thm_GlobalTheory_VB_IsVB_isTorsionFree
import Theorems.hex_51.hex_40.Thm_GlobalTheory_VB_finrank_stalk_eq_genRank
import Theorems.hex_f6.hex_0a.Thm_GlobalTheory_VB_genRank_cokernel
import Theorems.hex_ff.hex_cf.Thm_GlobalTheory_VB_genRank_sat
import Theorems.hex_21.hex_f4.Thm_GlobalTheory_VB_isVB_of_basis_stalk
import Theorems.hex_66.hex_2b.Thm_P2M_GlobalTheory_VB_isSaturated_sat__d4c132be90ee
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.Twist (resM germ_resM)
open GlobalTheory.QCoh (stalkLinear)
open GlobalTheory GlobalTheory.VB
variable {X : Scheme.{0}} [IsIntegral X] {F G : X.Modules}
namespace GlobalTheory.VB
theorem _root_.solution : ∀ (C : Scheme.{0}) [IsIntegral C] [IsLocallyNoetherian C] (F G : C.Modules) (r : ℕ) (φ : G ⟶ F), IsVB F (r + 1) → IsVB G 1 → Mono φ → (∀ x : C, IsPrincipalIdealRing (C.presheaf.stalk x) ∨ ∃ ρ : (F.presheaf.stalk x :) →ₗ[C.presheaf.stalk x] (G.presheaf.stalk x :), ρ ∘ₗ GlobalTheory.QCoh.stalkLinear φ x = LinearMap.id) → IsVB (Limits.cokernel (satι φ)) r := by
  intro C _ _ F G r φ hF hG _ H
  have := hF.isFiniteQC
  have := hG.isFiniteQC
  have hr : genRank (Limits.cokernel (satι φ)) = r := by
    have := genRank_cokernel (satι φ)
    rw [genRank_sat, hF.genRank_eq, hG.genRank_eq] at this
    omega
  refine isVB_of_basis_stalk C _ r fun x => ?_
  suffices Module.Free (C.presheaf.stalk x) ((Limits.cokernel (satι φ)).presheaf.stalk x :) from
    ⟨Module.finBasisOfFinrankEq _ _ ((finrank_stalk_eq_genRank x).trans hr)⟩
  rcases H x with h | ⟨ρ, hρ⟩
  · have := IsTorsionFree.isTorsionFree_stalk (isSaturated_satι φ) x
    infer_instance
  · obtain ⟨U, e, -, hxU, -, he⟩ := hF.exists_affine (V := ⊤) (x := x) trivial
    have := Module.Free.of_basis (he.stalkBasis x hxU)
    have := hF.isTorsionFree.isTorsionFree_stalk x
    have ex := (QCoh.exact_iff_stalkLinear _).1 (ShortComplex.exact_cokernel (satι φ)) x
    have := projective_of_retraction_of_smul_mem (stalkLinear φ x) ρ hρ
      (stalkLinear (Limits.cokernel.π (satι φ)) x) (QCoh.stalkLinear_surjective _ x)
      (fun n => (ex _).2 ⟨stalkLinear (toSat φ) x n, by
        rw [← LinearMap.comp_apply, ← QCoh.stalkLinear_comp, toSat_ι]⟩)
      (fun m hm => exists_smul_mem_of_mem_range_satι φ x ((ex _).1 hm))
    exact Module.free_of_flat_of_isLocalRing
end GlobalTheory.VB
