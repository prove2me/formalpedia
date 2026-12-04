-- Prove2me | solution 1 for GlobalTheory.LevelCover.good_push_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:06:52.631884+00:00
-- url     : https://prove2.me/submissions/de1ef998-bd9d-4425-a311-f0e38dc9d3f1

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Theorems.hex_e1.hex_2e.Thm_GlobalTheory_SymBaseChange_pushPt_injective
import Theorems.hex_d8.hex_11.Thm_GlobalTheory_weilIs_grpPullback_of_comm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.LevelCover
variable {S : Scheme.{0}}
namespace GlobalTheory.LevelCover
theorem _root_.solution {S' : Scheme.{0}} (P : Out.PolAV S) (g N' : ℕ) (c : Γ(S, ⊤)ˣ)
    (Q : Fin (2 * g) → (Out.baseOver S ⟶ P.A)) {G' : Over S'} [GrpObj G'] {f : S' ⟶ S} {φ : G'.left ⟶ P.A.left}
    (h : IsGrpPullback G' P.A f φ) {L' : LB G'.left} (hL' : L'.IsLB) (hb : LBIso L' (P.L.pull φ))
    (pt : Fin (2 * g) → (Out.baseOver S' ⟶ G')) :
    Good P g N' c Q (Over.mk ((Out.baseOver S').hom ≫ f)) (fun i => pushPt h.1.w (pt i)) ↔
      (∀ i, pt i ^ (N' ^ 2) = 1) ∧ (∀ i, (pt i ^ N').left ≫ φ = f ≫ (Q i).left) ∧
        ∀ i j, Out.WeilIs G' L' (N' ^ 2 : ℕ) (pt i) (pt j)
          (Units.map f.appTop.hom.toMonoidHom c ^ Out.stdSymp g i j) := by
  have := P.isAb.comm
  have pw : ∀ (x : Out.baseOver S' ⟶ G') (m : ℕ), pushPt h.1.w x ^ m = pushPt h.1.w (x ^ m) := fun x m =>
    (map_pow (pushHom h _) x m).symm
  have e : (Out.baseOver S').hom ≫ f = f := Category.id_comp _
  refine and_congr (forall_congr' fun i => ?_) (and_congr (forall_congr' fun i => ?_)
    (forall_congr' fun i => forall_congr' fun j => ?_))
  · rw [pw]
    have o : pushPt h.1.w (1 : Out.baseOver S' ⟶ G') = 1 := map_one (pushHom h _)
    exact ⟨fun e => SymBaseChange.pushPt_injective h (e.trans o.symm), fun e => by rw [e, o]⟩
  · rw [pw]
    have e' : ((Out.baseOver S').hom ≫ f) ≫ (Q i).left = f ≫ (Q i).left := by rw [e]
    exact ⟨fun a => (congrArg (·.left) a).trans e', fun a => Over.OverMorphism.ext (a.trans e'.symm)⟩
  · rw [weilIs_grpPullback_of_comm S S' P.A G' f φ P.L L' P.isLB hL' h hb (Out.baseOver S') _ (pt i) (pt j)
      (pushPt h.1.w (pt i)) (pushPt h.1.w (pt j)) _ rfl rfl]
    have e' : Units.map ((Out.baseOver S').hom ≫ f).appTop.hom.toMonoidHom c =
      Units.map f.appTop.hom.toMonoidHom c := by rw [e]
    exact iff_of_eq (congrArg (fun u => Out.WeilIs P.A P.L (N' ^ 2 : ℕ) _ _ (u ^ Out.stdSymp g i j)) e')
end GlobalTheory.LevelCover
