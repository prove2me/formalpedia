-- Prove2me | solution 1 for GlobalTheory.UnifDescent.level_of_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:05:09.709953+00:00
-- url     : https://prove2.me/submissions/0adf6942-ea3e-4104-af28-4ec50d7f2130

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_97.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsUniquePartner
import Definitions.hex_11.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_MorAlgSt
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_8b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEqIffExpansionEq
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsTwistBasisOffPrime
import Definitions.hex_42.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijOfOnto
import Definitions.hex_1a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfExpBij
import Definitions.hex_39.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamOfIsPullDeg
import Definitions.hex_d6.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFamFieldPull
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Definitions.hex_48.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankFamOfLaws
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_bf.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionOfIntegralSectionIsIntegral
import Definitions.hex_30.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationChartValueFormsCorrespondStatement
import Definitions.hex_70.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueExpansionSectionAdmissibleBaseStatement
import Definitions.hex_ef.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnifOfCmp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_07.hex_05.Thm_GlobalTheory_FamFieldPull_cPoint_left_pr
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_FamFieldPull_mul_left_pr
import Theorems.hex_a0.hex_c2.Thm_GlobalTheory_FamFieldPull_one_left_pr
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_b6.hex_25.Thm_GlobalTheory_ThickIso_pmaps_of_good
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifDescent
open ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamFieldPull
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'}
  {φ : R →+* R'} {D : DegData R I} {D' : DegData R' I'}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {A' : PolAV (Spec (CommRingCat.of (FractionRing R')))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  {G' : Over (Spec (CommRingCat.of R'))} [GrpObj G'] [IsCommMonObj G']
namespace GlobalTheory.UnifDescent
theorem _root_.solution (hI : I.map φ ≤ I') (U : PreU I D.toPre A G) (U' : PreU I' D'.toPre A' G')
    (U₀ : UnifPre I D A G) (U₀' : UnifPre I' D' A' G') (hU : Under U U₀) (hU' : Under U' U₀') {F : G'.left ⟶ G.left}
    (C : Cmp φ U U' F) (hD : IsPullDeg φ D.toPre D'.toPre) (hβ : prA hD = C.β) (hv : HEq hD.w C.v)
    (hx : hD.xe = C.xe) :
    ∃ wL : LB.Iso U₀'.LG.L (U₀.LG.L.pull F), wL.IsGen ∧ (∃ he : eSec G' ≫ F = specOf φ ≫ eSec G,
      LB.Gen.Maps (LB.linCombIso wL (K := PUnit) (fun _ => eSec G') (fun _ => 1)) U₀'.LG.rig
        (rigPullOf F (specOf φ) he U₀.LG.L U₀.LG.rig)) ∧ ∀ e, Level hD U₀ U₀' F wL e := by
  obtain ⟨pb, wL, wL_map, β, pbB, v, v_gen, xe, c_pr, lev⟩ := C
  obtain ⟨_, _, _, _, LG, _, _, _, _, _, gt, _, _, w, _, _, _, _, _⟩ := U₀
  obtain ⟨_, _, _, _, LG', _, _, _, _, _, gt', _, _, w', _, _, _, _, _⟩ := U₀'
  obtain ⟨-, h₂, -, -, h₅, h₆⟩ := hU
  obtain ⟨-, h₂', -, -, h₅', h₆'⟩ := hU'
  dsimp only at h₂ h₅ h₆ h₂' h₅' h₆' hβ hv hx
  subst h₂ h₅ h₂' h₅' hβ hx
  obtain rfl := eq_of_heq h₆
  obtain rfl := eq_of_heq h₆'
  obtain rfl := eq_of_heq hv
  have he : eSec G' ≫ F = specOf φ ≫ eSec G := (cubeMapOf pb).e_comm
  refine ⟨wL, wL_map.gen, ⟨he, ?_⟩, fun e => ?_⟩
  · refine (maps_iff wL _ (fun _ => eSec G) _ U'.P.L.rig U.P.L.rig (specOf φ) _
      (rigPull_le F (specOf φ) he U.P.L.L) (fun _ => rfl)).2 ?_
    refine ThickIso.pmaps_of_good ((isGen_iff wL).1 wL_map.gen) U.P.L.isLB U'.P.L.isLB (fun _ => he)
      U'.P.L.rigGen U.P.L.rigGen fun y J J' hJ hJ' => ?_
    have e := (wL_map.vals (𝟙_ _) y J' J hJ' hJ _ (fun _ => rfl)).1
    rw [Fintype.prod_unique, zpow_one]
    exact e
  · obtain ⟨q, hq⟩ : ∃ q : Spec (CommRingCat.of (R' ⧸ I' ^ (e + 1))) ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1))),
        q ≫ thick R I e = thick R' I' e ≫ specOf φ := by
      refine ⟨Spec.map (CommRingCat.ofHom (Ideal.quotientMap (I' ^ (e + 1)) φ ?_)), ?_⟩
      · exact Ideal.map_le_iff_le_comap.1 ((Ideal.map_pow φ I _).le.trans (Ideal.pow_right_mono hI _))
      · simp only [thick, specOf, ← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.quotientMap_comp_mk]
    obtain ⟨h, hh⟩ : ∃ h : (thickObj R' I' e G').left ⟶ (thickObj R I e G).left,
        h ≫ (fstG I e G).left = (fstG I' e G').left ≫ F :=
      ⟨pullback.lift ((fstG I' e G').left ≫ F) (pullback.snd G'.hom (thick R' I' e) ≫ q) (by
        rw [Category.assoc, pb.1.w, Category.assoc, hq, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) pullback.condition), pullback.lift_fst _ _ _⟩
    have ho : h ≫ ((Over.map (thick R I e)).obj (thickObj R I e G)).hom =
        ((Over.map (thick R' I' e)).obj (thickObj R' I' e G')).hom ≫ specOf φ := by
      rw [← Over.w (fstG I e G), ← Over.w (fstG I' e G'), ← Category.assoc, hh, Category.assoc, Category.assoc, pb.1.w]
    have lv := fun Z (r : Z ⟶ _) => lev e Z r (r ≫ h) (by rw [Category.assoc, hh])
    have hp : (U'.gt e).pG.left ≫ prA hD = h ≫ (U.gt e).pG.left := by
      simpa only [Category.id_comp] using (lv _ (𝟙 _)).1
    have hO : ∀ x κ, D'.toPre.Oφ (U'.gt e).pG x κ ≫ prA hD = h ≫ D.toPre.Oφ (U.gt e).pG (hD.xe x) κ := fun x κ => by
      have c := cPoint_left_pr hD (T' := (Over.map (thick R' I' e)).obj (thickObj R' I' e G'))
        (T := (Over.map (thick R I e)).obj (thickObj R I e G)) h ho x
      fin_cases κ
      · exact mul_left_pr hD (T' := (Over.map (thick R' I' e)).obj (thickObj R' I' e G'))
          (T := (Over.map (thick R I e)).obj (thickObj R I e G)) h ho hp c
      · exact c
      · exact hp
      · exact one_left_pr hD (T' := (Over.map (thick R' I' e)).obj (thickObj R' I' e G'))
          (T := (Over.map (thick R I e)).obj (thickObj R I e G)) h ho
    refine ⟨h, hh, ⟨hp, fun x => ⟨hO x, ?_⟩⟩, fun Z r z jM jM' jL jL' hM hM' hL hL' => ?_⟩
    · refine ThickIso.pmaps_of_good ((isGen_iff hD.w).1 hD.w_gen) D.toPre.P.isLB D'.toPre.P.isLB (hO x)
        ((U'.gt e).t_gen x) ((U.gt e).t_gen _) fun y J J' hJ hJ' => ?_
      exact (((lv _ (𝟙 _)).2 y J J' hJ hJ').1 x).trans (mul_comm _ _)
    · obtain ⟨J, hJ, eJ⟩ := exists_good D.toPre.P.L D.toPre.P.isLB z (fun _ : Unit => (r ≫ h) ≫ (U.gt e).pG.left)
        (fun _ => jM) (fun _ _ _ => rfl) (fun _ => by rw [Category.assoc, ← hp]; exact hM)
      obtain ⟨J', hJ', eJ'⟩ := exists_good D'.toPre.P.L D'.toPre.P.isLB z (fun _ : Unit => r ≫ (U'.gt e).pG.left)
        (fun _ => jM') (fun _ _ _ => rfl) (fun _ => hM')
      obtain rfl := eJ ()
      obtain rfl := eJ' ()
      refine ((lv Z r).2 z J J' hJ hJ').2 jL jL' ?_ hL'
      show (h ≫ (fstG I e G).left) (r z) ∈ _
      rw [hh]; exact hL
end GlobalTheory.UnifDescent
