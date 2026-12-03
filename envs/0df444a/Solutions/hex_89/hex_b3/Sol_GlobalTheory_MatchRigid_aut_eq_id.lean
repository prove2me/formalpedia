-- Prove2me | solution 1 for GlobalTheory.MatchRigid.aut_eq_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:57:13.624252+00:00
-- url     : https://prove2.me/submissions/31dad2b3-6e1a-415c-9045-2a81dd16f9b7

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_a8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOneOfPosDefForm
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_ca.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsoPullCancel
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_1d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsEqNsmulOfForallAddChar
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_WeilIsGrpPullbackIff
import Definitions.hex_a6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqOfDominantGeometricPointsOfUnramified
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_42.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveRep
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c2.hex_ec.Thm_GlobalTheory_exists_iso_pull_cancel
import Theorems.hex_17.hex_93.Thm_GlobalTheory_fix_torsion_of_fix_geometric_of_isDominant
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_d9.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_chartPull
import Theorems.hex_0e.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_of_iso
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.MatchRigid
namespace GlobalTheory.MatchRigid
theorem _root_.solution (hL : Laws) {S : Scheme.{0}} [IsLocallyNoetherian S] [IsReduced S] (P : PolAV S) {F : Type} [Field F]
    [IsAlgClosed F] (t : Sp F ⟶ S) [IsDominant t] {M : ℕ} (hM : 3 ≤ M) (hF : (M : F) ≠ 0) (θ : P.A ≅ P.A)
    [IsMonHom θ.hom] (w : LB.Iso P.L (P.L.pull θ.hom.left)) (hw : w.IsGen)
    (hfix : ∀ x : Over.mk t ⟶ P.A, x ^ M = 1 → x ≫ θ.hom = x) : θ.hom = 𝟙 _ := by
  obtain ⟨P', g, hg, -, hm, s, hs⟩ := hL.polBaseChange S _ t P
  have hp : IsGrpPullback P'.A P.A t g := ⟨hg, fun T x y x₀ y₀ hx hy => by
    rw [(Over.OverMorphism.ext hx : x₀ = toBase hg.w x), (Over.OverMorphism.ext hy : y₀ = toBase hg.w y), ← hm]
    rfl⟩
  obtain ⟨w', hw'⟩ := LBIso.symm (⟨s, hs⟩ : LBIso _ _)
  have hp' : IsGrpPullback P'.A P.A t (g ≫ θ.hom.left) :=
    (hp.comp (isGrpPullback_of_iso θ)).congr (Category.comp_id _) rfl
  obtain ⟨θ', hθ', e'⟩ := grpPullback_iso hp' hp
  obtain ⟨w₁, T⟩ := exists_comp P.isLB w w' ((isGen_iff _).1 hw) ((isGen_iff _).1 hw') P.isLB P'.isLB
  have g₁ : w₁.IsGen := (isGen_iff _).2 (T.pgen_comp P.isLB ((isGen_iff _).1 hw) ((isGen_iff _).1 hw'))
  obtain ⟨wθ, -, hwθ, -, -⟩ := exists_iso_pull_cancel P.isLB P'.isLB P'.isLB e' w₁ w' g₁ hw'
  have hMu : IsUnit (M : Γ(Sp F, ⊤)) := by
    simpa using (IsUnit.mk0 _ hF).map (Scheme.ΓSpecIso (CommRingCat.of F)).inv.hom
  have key : θ'.hom = 𝟙 _ := by
    refine hL.serre _ P' M hM θ' hθ' (fun _ => ⟨⊤, trivial, ?_⟩)
      (fix_torsion_of_fix_geometric_of_isDominant hL.mulN P' M (by omega) hMu (𝟙 _) θ'.hom hθ' fun y hy => ?_)
    · obtain ⟨u, hu⟩ := gen_of_iso ((isGen_iff wθ).1 hwθ) (P'.A.hom ⁻¹ᵁ ⊤).ι
      refine gen_chartPull (chartPullOut P'.L _ _ _ _ fun n => ?_) u hu
      fin_cases n
      exacts [rfl, (Category.comp_id _).symm]
    · let ρ : Over.mk t ⟶ Over.mk (𝟙 _ ≫ t) := Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.id_comp _))
      let Φ : (Over.mk (𝟙 (Sp F)) ⟶ P'.A) →* (Over.mk t ⟶ P.A) :=
        MonoidHom.mk' (fun y => ρ ≫ toBase hg.w y) (fun a b => by rw [hm, MonObj.comp_mul])
      have hΦ : ∀ y, (Φ y).left = y.left ≫ g := fun y => Category.id_comp _
      have h := congrArg Over.Hom.left (hfix (Φ y) (by rw [← map_pow, hy, map_one]))
      rw [Over.comp_left, hΦ] at h
      refine Over.OverMorphism.ext (hg.hom_ext ?_ (by rw [Over.w, Over.w]))
      rw [Over.comp_left, Category.assoc, e', ← Category.assoc, h]
  rw [key, Over.id_left, Category.id_comp] at e'
  have := P.isAb.smooth
  have := P.isAb.proper
  have := IsSchemeTheoreticallyDominant.of_isDominant t
  have : IsSchemeTheoreticallyDominant g := IsSchemeTheoreticallyDominant.of_isPullback hg.flip
  refine Over.OverMorphism.ext (hom_ext_of_isSchemeTheoreticallyDominant g P.A.hom ?_ (by rw [Over.w, Over.w]))
  rw [← e', Over.id_left, Category.comp_id]
end GlobalTheory.MatchRigid
