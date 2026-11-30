-- Prove2me | solution 1 for GlobalTheory.ValuesIdent.exists_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:40:39.353868+00:00
-- url     : https://prove2.me/submissions/c38d2443-cb82-4df3-9bca-52c62bc34042

import Mathlib
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_b1.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsFib
import Definitions.hex_78.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationDataIsoOfTwoWitnesses
import Definitions.hex_0d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsPullCubicalOfIso
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_b7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPullbackDegenerationOfValuesIsoDvr
import Theorems.hex_61.hex_4d.Thm_GlobalTheory_ValuesIdent_exists_global_unit
import Theorems.hex_88.hex_39.Thm_GlobalTheory_ValuesIdent_good
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_ArcPull_mul_push
import Theorems.hex_dd.hex_ae.Thm_GlobalTheory_ArcPull_pmaps_om
import Theorems.hex_59.hex_fb.Thm_GlobalTheory_CommPairing_surj_fst
import Theorems.hex_3c.hex_de.Thm_GlobalTheory_CommutatorPairing_surj_fst
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_WeilCube_surj_fst
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_8d.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_surj_fst
import Theorems.hex_79.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStk_valF
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ValuesIdent
open GlobalTheory.ArcPull (om pmaps_om mul_push)
variable {R : Type} [CommRing R] [IsDomain R] {D D' : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
  {N N' : NumD F}
namespace GlobalTheory.ValuesIdent
theorem _root_.solution (hG : GlobalFnsSt) {Φ : D'.P.A.left ⟶ D.P.A.left} {wD : LB.Iso D'.P.L (D.P.L.pull Φ)} (gD : PGen wD)
    (ν : NumOf D F N) (ν' : NumOf D' F N') {φ : TF (R := R) F ⊗ D.P.A ≅ TF (R := R) F ⊗ D'.P.A} (w : AbPartIso.BunIso φ)
    (hw : w.IsGen) (hq : (φ.hom ≫ snd _ _).left ≫ Φ = (snd (TF (R := R) F) D.P.A).left) (f : N.A → N'.A)
    (hc : ∀ x, AbPartIso.Carries ν ν' φ x (f x)) (z : Sp F) : ∃ κ : (Sp F).presheaf.stalk z, ∀ x,
      (om wD z ν.J ν'.J (ν'.eA (f x)).left).val * toStk z (AbPartIso.wVal ν ν' w f x) = κ := by
  have gw' := (isGen_iff w).1 hw
  obtain ⟨w₂, T⟩ := exists_comp D'.P.isLB wD w gD gw' D.P.isLB (pull_isLB D.P.isLB _)
  obtain ⟨u, hu⟩ := exists_global_unit D.P.isLB hq w₂ (T.pgen_comp D'.P.isLB gD gw')
  obtain ⟨c, hc'⟩ := surj_fst hG D.P.isAb (TF (R := R) F) u.val
  refine ⟨gs (𝟙 (Sp F)) z ⊤ c, fun x => ?_⟩
  let r : Sp F ⟶ (TF (R := R) F ⊗ D.P.A).left := (lift (𝟙 (TF (R := R) F)) (ν.eA x)).left
  have r₁ : r ≫ (snd (TF (R := R) F) D.P.A).left = (ν.eA x).left := congrArg Over.Hom.left (lift_snd _ _)
  have r₀ : r ≫ (fst (TF (R := R) F) D.P.A).left = 𝟙 _ := congrArg Over.Hom.left (lift_fst _ _)
  have r₂ : r ≫ (φ.hom ≫ snd _ _).left = (ν'.eA (f x)).left :=
    congrArg Over.Hom.left ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ snd _ _) (hc x)).trans (lift_snd _ _)))
  have r₃ : (ν'.eA (f x)).left ≫ Φ = (ν.eA x).left := by rw [← r₂, Category.assoc, hq, r₁]
  have m₁ : (snd (TF (R := R) F) D.P.A).left (r z) ∈ D.P.L.U (ν.J (ν.eA x).left) :=
    (congrArg (fun q => q z ∈ D.P.L.U (ν.J (ν.eA x).left)) r₁).mpr (good ν z _)
  have m₂ : (φ.hom ≫ snd _ _).left (r z) ∈ D'.P.L.U (ν'.J (ν'.eA (f x)).left) :=
    (congrArg (fun q => q z ∈ D'.P.L.U (ν'.J (ν'.eA (f x)).left)) r₂).mpr (good ν' z _)
  have m₃ : Φ ((φ.hom ≫ snd _ _).left (r z)) ∈ D.P.L.U (ν.J (ν.eA x).left) :=
    (congrArg (fun q => q (r z) ∈ D.P.L.U (ν.J (ν.eA x).left)) hq).mpr m₁
  have e := (T _ r z _ _ (fun _ => ν.J (ν.eA x).left) m₃ m₂ (mem_pull.2 m₁)).symm.trans (hu _ r z _ m₁)
  rw [r₂] at e
  have e₁ : toStk z (AbPartIso.wVal ν ν' w f x) =
      (gw w r z (ν'.J (ν'.eA (f x)).left) (fun _ => ν.J (ν.eA x).left)).val :=
    toStk_valF r ((D'.P.L.pull _).U (fun _ => ν'.J (ν'.eA (f x)).left) ⊓ (D.P.L.pull _).U (fun _ => ν.J (ν.eA x).left)) z
      ⟨mem_pull.2 m₂, mem_pull.2 m₁⟩ _
  rw [e₁, om, r₃, ← Units.val_mul, e, ← gs_unit r z ⊤ trivial, ← hc', ← r₀]
  exact gs_pull r _ z ⊤ trivial c
end GlobalTheory.ValuesIdent
