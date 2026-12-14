-- Prove2me | solution 1 for GlobalTheory.GlueRat.exists_unit_of_local
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:39:57.229322+00:00
-- url     : https://prove2.me/submissions/153ba871-ea1f-4ef7-84b5-e624f6fcba8e

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_98.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoOfCompatibleRationalLocalUnits
import Theorems.hex_4b.hex_bc.Thm_GlobalTheory_ThetaUniq_exists_unit_of_local
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.GlueRat
variable {S : Scheme.{0}} [IsIntegral S]

theorem solution {W : S.Opens} (f : S.presheaf.stalk (genericPoint S))
    (H : ∀ x ∈ W, ∃ (V : S.Opens) (_ : V ≤ W) (_ : x ∈ V) (u : Γ(S, V)ˣ),
      ∀ h : genericPoint S ∈ V, S.presheaf.germ V (genericPoint S) h (u : Γ(S, V)) = f) :
    ∃ s : Γ(S, W)ˣ, ∀ h : genericPoint S ∈ W, S.presheaf.germ W (genericPoint S) h (s : Γ(S, W)) = f := by
  choose V hVW hxV u hu using H
  have hgen : ∀ (O : S.Opens) (y : S), y ∈ O → genericPoint S ∈ O := fun O y hy =>
    ((genericPoint_spec S).mem_open_set_iff O.isOpen).mpr ⟨y, trivial, hy⟩
  have hcover : W ≤ iSup (fun i : W => V i.1 i.2) := fun y hy =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxV y hy⟩
  have key : ∀ sf : (i : W) → Γ(S, V i.1 i.2),
      (∀ i j : W, S.presheaf.germ (V i.1 i.2) (genericPoint S) (hgen _ _ (hxV i.1 i.2)) (sf i)
        = S.presheaf.germ (V j.1 j.2) (genericPoint S) (hgen _ _ (hxV j.1 j.2)) (sf j)) →
      TopCat.Presheaf.IsCompatible S.sheaf.1 (fun i : W => V i.1 i.2) sf := by
    intro sf hsf i j
    apply TopCat.Presheaf.section_ext S.sheaf (V i.1 i.2 ⊓ V j.1 j.2)
    intro y hy
    have hη : genericPoint S ∈ V i.1 i.2 ⊓ V j.1 j.2 := hgen _ y hy
    have heq : S.presheaf.map (CategoryTheory.homOfLE inf_le_left :
          V i.1 i.2 ⊓ V j.1 j.2 ⟶ V i.1 i.2).op (sf i)
        = S.presheaf.map (CategoryTheory.homOfLE inf_le_right :
          V i.1 i.2 ⊓ V j.1 j.2 ⟶ V j.1 j.2).op (sf j) := by
      apply AlgebraicGeometry.germ_injective_of_isIntegral S (genericPoint S) hη
      rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
      exact hsf i j
    exact congrArg _ heq
  have hsf1 : ∀ i j : W,
      S.presheaf.germ (V i.1 i.2) (genericPoint S) (hgen _ _ (hxV i.1 i.2)) (u i.1 i.2 : Γ(S, V i.1 i.2))
        = S.presheaf.germ (V j.1 j.2) (genericPoint S) (hgen _ _ (hxV j.1 j.2))
          (u j.1 j.2 : Γ(S, V j.1 j.2)) := fun i j => by
    rw [hu i.1 i.2, hu j.1 j.2]
  have hsf2 : ∀ i j : W,
      S.presheaf.germ (V i.1 i.2) (genericPoint S) (hgen _ _ (hxV i.1 i.2))
          (((u i.1 i.2)⁻¹ : Γ(S, V i.1 i.2)ˣ) : Γ(S, V i.1 i.2))
        = S.presheaf.germ (V j.1 j.2) (genericPoint S) (hgen _ _ (hxV j.1 j.2))
          (((u j.1 j.2)⁻¹ : Γ(S, V j.1 j.2)ˣ) : Γ(S, V j.1 j.2)) := fun i j => by
    have h1 : S.presheaf.germ (V i.1 i.2) (genericPoint S) (hgen _ _ (hxV i.1 i.2))
          (((u i.1 i.2)⁻¹ : Γ(S, V i.1 i.2)ˣ) : Γ(S, V i.1 i.2)) * f = 1 := by
      rw [← hu i.1 i.2 (hgen _ _ (hxV i.1 i.2)), ← map_mul, Units.inv_mul, map_one]
    have h2 : f * S.presheaf.germ (V j.1 j.2) (genericPoint S) (hgen _ _ (hxV j.1 j.2))
          (((u j.1 j.2)⁻¹ : Γ(S, V j.1 j.2)ˣ) : Γ(S, V j.1 j.2)) = 1 := by
      rw [← hu j.1 j.2 (hgen _ _ (hxV j.1 j.2)), ← map_mul, Units.mul_inv, map_one]
    exact left_inv_eq_right_inv h1 h2
  obtain ⟨s, hs', -⟩ : ∃! s : Γ(S, W), ∀ i : W,
      S.presheaf.map (CategoryTheory.homOfLE (hVW i.1 i.2)).op s = (u i.1 i.2 : Γ(S, V i.1 i.2)) :=
    TopCat.Sheaf.existsUnique_gluing' S.sheaf (fun i : W => V i.1 i.2) W
      (fun i => CategoryTheory.homOfLE (hVW i.1 i.2)) hcover
      (fun i => (u i.1 i.2 : Γ(S, V i.1 i.2))) (key _ hsf1)
  obtain ⟨t, ht', -⟩ : ∃! t : Γ(S, W), ∀ i : W,
      S.presheaf.map (CategoryTheory.homOfLE (hVW i.1 i.2)).op t
        = (((u i.1 i.2)⁻¹ : Γ(S, V i.1 i.2)ˣ) : Γ(S, V i.1 i.2)) :=
    TopCat.Sheaf.existsUnique_gluing' S.sheaf (fun i : W => V i.1 i.2) W
      (fun i => CategoryTheory.homOfLE (hVW i.1 i.2)) hcover
      (fun i => (((u i.1 i.2)⁻¹ : Γ(S, V i.1 i.2)ˣ) : Γ(S, V i.1 i.2))) (key _ hsf2)
  have hst : s * t = 1 := by
    apply TopCat.Sheaf.eq_of_locally_eq' S.sheaf (fun i : W => V i.1 i.2) W
      (fun i => CategoryTheory.homOfLE (hVW i.1 i.2)) hcover
    intro i
    change S.presheaf.map (CategoryTheory.homOfLE (hVW i.1 i.2)).op (s * t)
      = S.presheaf.map (CategoryTheory.homOfLE (hVW i.1 i.2)).op 1
    rw [map_mul, map_one, hs' i, ht' i, Units.mul_inv]
  refine ⟨⟨s, t, hst, by rw [_root_.mul_comm]; exact hst⟩, fun h => ?_⟩
  change S.presheaf.germ W (genericPoint S) h s = f
  rw [← TopCat.Presheaf.germ_res_apply S.presheaf (CategoryTheory.homOfLE (hVW _ h)) (genericPoint S)
    (hxV _ h) s, hs' ⟨genericPoint S, h⟩]
  exact hu _ h _
