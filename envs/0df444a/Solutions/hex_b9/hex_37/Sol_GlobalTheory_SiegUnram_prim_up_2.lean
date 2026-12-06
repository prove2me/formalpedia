-- Prove2me | solution 2 for GlobalTheory.SiegUnram.prim_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:47:09.546316+00:00
-- url     : https://prove2.me/submissions/7dae96a0-475d-4df9-9fd8-5d21d64ea3dd

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_c5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbers
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnramifiedQuasiFiniteOfTangent
import Definitions.hex_2b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevel
import Theorems.hex_3b.hex_a6.Thm_GlobalTheory_SiegUnram_iso_up
import Theorems.hex_32.hex_34.Thm_GlobalTheory_SiegUnram_iso_cubeLB_pull
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegUnram
open GlobalTheory.FamRep
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] [IsCommMonObj G] [IsCommMonObj G']
  {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (h : IsGrpPullback G' G f φ) {L : LB G.left} {L' : LB G'.left}
include h
namespace GlobalTheory.SiegUnram
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) (H : LBIso L' (L.pull φ)) {w v : G ⟶ G} {w' v' : G' ⟶ G'}
    (hw : w'.left ≫ φ = φ ≫ w.left) (hv : v'.left ≫ φ = φ ≫ v.left) (A₁ : w * v = 𝟙 G)
    (A₂ : LBIso (cubeLB G ![fst G G ≫ w, snd G G] L) (cubeLB G ![fst G G, snd G G ≫ v] L))
    (A₃ : LBIso L (cubeLB G ![𝟙 G, w] L)) :
    w' * v' = 𝟙 G' ∧ LBIso (cubeLB G' ![fst G' G' ≫ w', snd G' G'] L') (cubeLB G' ![fst G' G', snd G' G' ≫ v'] L') ∧
      LBIso L' (cubeLB G' ![𝟙 G', w'] L') := by
  let U : Over.mk (G'.hom ≫ f) ⟶ G := Over.homMk φ h.1.w
  let V : Over.mk ((G' ⊗ G').hom ≫ f) ⟶ G ⊗ G := lift (pushPt h.1.w (fst G' G')) (pushPt h.1.w (snd G' G'))
  have e₁ : (fst G' G').left ≫ φ = V.left ≫ (fst G G).left :=
    congrArg (fun q => q.left) (show pushPt h.1.w (fst G' G') = V ≫ fst G G from (lift_fst _ _).symm)
  have e₂ : (snd G' G').left ≫ φ = V.left ≫ (snd G G).left :=
    congrArg (fun q => q.left) (show pushPt h.1.w (snd G' G') = V ≫ snd G G from (lift_snd _ _).symm)
  refine ⟨Over.OverMorphism.ext (h.1.hom_ext ?_ (by rw [Over.w, Over.w])), ?_, ?_⟩
  · rw [← h.2 G' w' v' (U ≫ w) (U ≫ v) hw.symm hv.symm, ← MonObj.comp_mul, A₁]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact iso_up (DVR.linComb_isLB _ hL _ _) (DVR.linComb_isLB _ hL _ _) (DVR.linComb_isLB _ hL' _ _)
      (DVR.linComb_isLB _ hL' _ _)
      (iso_cubeLB_pull h V H (by rw [Over.comp_left, Over.comp_left, Category.assoc, hw, reassoc_of% e₁]) e₂)
      (iso_cubeLB_pull h V H e₁ (by rw [Over.comp_left, Over.comp_left, Category.assoc, hv, reassoc_of% e₂])) A₂
  · have i : LBIso (cubeLB G' ![𝟙 G', w'] L') ((cubeLB G ![𝟙 G, w] L).pull φ) :=
      iso_cubeLB_pull h U H ((Category.id_comp _).trans (Category.comp_id _).symm) hw
    have a : (cubeLB G ![𝟙 G, w] L).IsLB := DVR.linComb_isLB _ hL _ _
    have a' : (cubeLB G' ![𝟙 G', w'] L').IsLB := DVR.linComb_isLB _ hL' _ _
    exact iso_up hL a hL' a' H i A₃
end GlobalTheory.SiegUnram
