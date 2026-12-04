-- Prove2me | solution 1 for GlobalTheory.pmaps_rig_of_thick_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:48:52.302864+00:00
-- url     : https://prove2.me/submissions/7f596b1f-7674-4ca5-836e-46e9e8eb4544

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_44.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartIsoIsMonHomAndRigidified
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Definitions.hex_45.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickeningsStatement
import Definitions.hex_1c.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GenericIsoExtendsSemiAbelianDvrInducingFormalStatement
import Definitions.hex_17.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsBundleIsoExtendingGenericStatement
import Definitions.hex_95.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoUniformisationsOfIsoDegenerationData
import Theorems.hex_9a.hex_7c.Thm_GlobalTheory_AbelianPartIso_pmaps_of_thickenings
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_36.hex_be.Thm_GlobalTheory_UnitValue_eSec_fGl
import Theorems.hex_67.hex_e1.Thm_GlobalTheory_UnitValue_eSec_pGl
import Theorems.hex_c1.hex_42.Thm_GlobalTheory_UnitValue_wv_rig
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) {D D' : DegData R I} {A A' : PolAV (Spec (CommRingCat.of (FractionRing R)))}
    {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
    (U : UnifPre I D A G) (U' : UnifPre I D' A' G') (hD : IsPullDeg (RingHom.id R) D.toPre D'.toPre)
    (j : ∀ e : ℕ, thickObj R I e G' ⟶ thickObj R I e G) (hj : ∀ e, IsMonHom (j e))
    {F : G'.left ⟶ G.left} (he : eSec G' ≫ F = eSec G)
    (wL : LB.Iso U'.LG.L (U.LG.L.pull F)) (hw : wL.IsGen)
    (H : ∀ (e : ℕ) (Z : Scheme.{0}) (r : Z ⟶ (thickObj R I e G').left) (z : Z) (jM : D.toPre.P.L.ι)
      (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι) (jL' : U'.LG.L.ι),
      (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) ((U'.gt e).pG.left (r z)) ∈
        D.toPre.P.L.U jM → (U'.gt e).pG.left (r z) ∈ D'.toPre.P.L.U jM' →
      (fstG I e G).left ((j e).left (r z)) ∈ U.LG.L.U jL → (fstG I e G').left (r z) ∈ U'.LG.L.U jL' →
      Geo.Tor.gw hD.w (r ≫ (U'.gt e).pG.left) z jM jM' * Geo.Tor.gw (U'.w e) r z jM' (fun _ => jL') =
        Geo.Tor.gw (U.w e) (r ≫ (j e).left) z jM (fun _ => jL) *
          Geo.Tor.gw wL (r ≫ (fstG I e G').left) z jL jL') :
    PMaps wL (K := PUnit) (fun _ => eSec G') (fun _ => eSec G) (fun _ => 1) U'.LG.rig U.LG.rig (𝟙 _) := by
  refine AbelianPartIso.pmaps_of_thickenings hI U.LG.isLB U'.LG.isLB wL hw _ _ he _ U'.LG.rigGen _ U.LG.rigGen
    fun e z p q hp hq => ?_
  have hs := Geo.Tor.specOf_id R
  have hB : eSec D'.toPre.P.A ≫ hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)) =
      eSec D.toPre.P.A := hD.he.trans ((congrArg (· ≫ _) hs).trans (Category.id_comp _))
  have hje : eSec (thickObj R I e G') ≫ (j e).left = eSec (thickObj R I e G) :=
    congrArg Over.Hom.left (hj e).one_hom
  obtain ⟨m, hm⟩ := Geo.Tor.exists_chart D.toPre.P.isLB ((UnitValue.thU R I e ≫ eSec D.toPre.P.A) z)
  obtain ⟨m', hm'⟩ := Geo.Tor.exists_chart D'.toPre.P.isLB ((UnitValue.thU R I e ≫ eSec D'.toPre.P.A) z)
  have hm₂ : (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)))
      ((UnitValue.thU R I e ≫ eSec D'.toPre.P.A) z) ∈ D.toPre.P.L.U m :=
    (congrArg (fun g => (UnitValue.thU R I e ≫ g) z ∈ D.toPre.P.L.U m) hB).mpr hm
  have e₁ := UnitValue.wv_rig U e z m p hm hp
  have e₂ := UnitValue.wv_rig U' e z m' q hm' hq
  have e₃ := (Geo.Tor.maps_iff hD.w _ (fun _ => eSec D.toPre.P.A) _ D'.toPre.rig D.toPre.rig
    (specOf (RingHom.id R)) _ (rigPull_le _ _ hD.he D.toPre.P.L) (fun _ => rfl)).1 hD.w_rig _
    (UnitValue.thU R I e) z (fun _ => m) (fun _ => m') (fun _ => hm₂) (fun _ => hm')
  have e₄ := H e _ (eSec (thickObj R I e G')) z m m' p q
    ((congrArg (fun g => (hD.e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R))) (g z) ∈
      D.toPre.P.L.U m) (UnitValue.eSec_pGl U' e)).mpr hm₂)
    ((congrArg (fun g => g z ∈ D'.toPre.P.L.U m') (UnitValue.eSec_pGl U' e)).mpr hm')
    ((congrArg (fun g => g z ∈ U.LG.L.U p)
      (((congrArg (· ≫ (fstG I e G).left) hje)).trans (UnitValue.eSec_fGl (G := G) e))).mpr hp)
    ((congrArg (fun g => g z ∈ U'.LG.L.U q) (UnitValue.eSec_fGl (G := G') e)).mpr hq)
  have ht : UnitValue.thU R I e ≫ specOf (RingHom.id R) = UnitValue.thU R I e :=
    (congrArg (_ ≫ ·) hs).trans (Category.comp_id _)
  rw [UnitValue.eSec_pGl U' e, UnitValue.eSec_fGl (G := G') e, hje] at e₄
  rw [ht, Fintype.prod_unique, zpow_one] at e₃
  exact mul_left_cancel (e₁.trans (e₃.trans ((congrArg _ e₂.symm).trans ((mul_assoc _ _ _).symm.trans
    ((congrArg (· * _) e₄).trans (mul_assoc _ _ _))))))
end GlobalTheory
