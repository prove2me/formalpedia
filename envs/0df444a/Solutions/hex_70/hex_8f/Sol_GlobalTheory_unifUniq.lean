-- Prove2me | solution 1 for GlobalTheory.unifUniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:48:28.519908+00:00
-- url     : https://prove2.me/submissions/8d37d3f4-7cc4-47d9-90ae-d40f1afa1aa9

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_26.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFiniteCubeInduction
import Definitions.hex_6f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCharacterGroupIso
import Definitions.hex_79.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisedAbelianSchemesIsoStatement
import Definitions.hex_44.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AbelianPartIsoIsMonHomAndRigidified
import Definitions.hex_4f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespondStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespondStatement
import Definitions.hex_1f.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IdentificationLinear
import Definitions.hex_ed.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUnique
import Theorems.hex_aa.hex_09.Thm_GlobalTheory_UnifUniq_exists_transport
import Theorems.hex_bd.hex_5c.Thm_GlobalTheory_UnifUniq_exists_isPullDeg_id
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_f7.hex_40.Thm_GlobalTheory_T_unifPre_c_and_coord_correspond_alt
import Theorems.hex_16.hex_de.Thm_GlobalTheory_T_uniformisation_polarised_abelianSchemes_iso
import Theorems.hex_3e.hex_b7.Thm_GlobalTheory_T_uniformisation_trivialisations_correspond
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_2b.hex_83.Thm_GlobalTheory_UnifLinear_identification_linear
import Theorems.hex_f2.hex_f1.Thm_GlobalTheory_abelianPartIso_isMonHom_and_rigidified
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_3d.hex_51.Thm_GlobalTheory_psiOnExists
import Theorems.hex_1b.hex_6f.Thm_GlobalTheory_unifPre_characterGroup_iso
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_91.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gw_isoPullId
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_78.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isoPullId_maps
import Theorems.hex_b1.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isoPullId_pgen
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_e5.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_res_eq_of_gm
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
set_option maxHeartbeats 800000
namespace GlobalTheory
theorem _root_.solution : GlobalFnsSt → SecBaseChangeSt → AmpleSt → UnifUniqSt := by
  intro hG hS hA R _ _ _ I hR D D' A A' G _ _ hsa U U' wL hwg hwm
  have hs := specOf_id R
  have he₀ : eSec G ≫ 𝟙 G.left = 𝟙 _ ≫ eSec G := (Category.comp_id _).trans (Category.id_comp _).symm
  have g₁ := (isGen_iff _).2 (isoPullId_pgen hwg (rfl : 𝟙 G.left = 𝟙 _))
  have m₁ := isoPullId_maps hwm (rfl : 𝟙 G.left = 𝟙 _) rfl he₀
  obtain ⟨Φ, w, hΦ⟩ := GlobalTheory.T.uniformisation_polarised_abelianSchemes_iso hG hS hA R I hR D D' A A' G hsa U.toUnifPre U'.toUnifPre _ he₀ g₁ m₁
  have hhom := abelianPartIso_isMonHom_and_rigidified R I hR D D' A A' G hsa U.toUnifPre U'.toUnifPre _ he₀ g₁ m₁
    Φ w hΦ
  obtain ⟨xe, hxe⟩ := unifPre_characterGroup_iso R I hR D D' A A' G hsa U.toUnifPre U'.toUnifPre
  have hc := GlobalTheory.T.unifPre_c_and_coord_correspond_alt hG R I hR D D' A A' G hsa U.toUnifPre U'.toUnifPre Φ w hΦ.1 hhom.1
    (fun e => (hΦ.2 e).1) xe hxe
  have hψ := GlobalTheory.T.uniformisation_trivialisations_correspond hG hS R I hR D D' A A' G hsa U.toUnifPre U'.toUnifPre _ he₀ g₁ m₁ (U.expand 1 le_rfl)
    (U'.expand 1 le_rfl) Φ w hΦ hhom xe hc
  have hlin := UnifLinear.identification_linear R I hR D D' A A' G hsa U.toUnifPre U'.toUnifPre Φ
    (fun e => (hΦ.2 e).1) xe hxe
  obtain ⟨hmon, hrig⟩ := hhom
  obtain ⟨hc₁, hc₂⟩ := hc
  have gp : IsGrpPullback D'.toPre.P.A D.toPre.P.A (specOf (RingHom.id R)) Φ.hom.left :=
    (isGrpPullback_of_iso Φ).congr hs.symm rfl
  obtain ⟨e, me, hF⟩ := grpPullback_iso gp (isGrpPullback_pullback D.toPre.P.A (specOf (RingHom.id R)))
  have hE : eSec D'.toPre.P.A ≫ Φ.hom.left = eSec D.toPre.P.A := by
    rw [eSec, eSec, ← Over.comp_left, IsMonHom.one_hom]
  have hc₁' : ∀ x, (D'.toPre.c x).left ≫ Φ.hom.left = (D.toPre.c (xe x)).left := fun x => by
    rw [← Over.comp_left, hc₁]
  have hact : ∀ (a' : D'.toPre.P.A ⟶ D'.toPre.P.A) (a : D.toPre.P.A ⟶ D.toPre.P.A), a' ≫ Φ.hom = Φ.hom ≫ a →
      a' ≫ e.hom = e.hom ≫ (Over.pullback (specOf (RingHom.id R))).map a := fun a' a h => by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · have a₂ : ((Over.pullback (specOf (RingHom.id R))).map a).left ≫
          pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)) = pullback.fst _ _ ≫ a.left :=
        pullback.lift_fst _ _ _
      have h' := congrArg (fun q => q.left) h
      simp only [Over.comp_left] at h'
      rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc]
      refine (congrArg (a'.left ≫ ·) hF).trans (h'.trans (Eq.symm ?_))
      refine (congrArg (e.hom.left ≫ ·) a₂).trans ?_
      rw [← Category.assoc]
      exact congrArg (· ≫ a.left) hF
    · exact (Over.w (a' ≫ e.hom)).trans (Over.w (e.hom ≫ (Over.pullback (specOf (RingHom.id R))).map a)).symm
  have hlin' : ∀ (O : Type) [Ring O] [StarRing O] [Module O D.toPre.X] [Module O D'.toPre.X]
      (ιD : D.toPre.OAct O) (ιD' : D'.toPre.OAct O) (ιA : A.OAct O) (ιA' : A'.OAct O)
      (ιG : RingAct G O), U.OLinear O ιD ιA ιG → U'.OLinear O ιD' ιA' ιG →
      (∀ (a : O) (y : D'.toPre.X), xe (a • y) = a • xe y) ∧
      ∀ a, ιD'.onB.act a ≫ e.hom = e.hom ≫ (Over.pullback (specOf (RingHom.id R))).map (ιD.onB.act a) :=
    fun O _ _ _ _ ιD ιD' ιA ιA' ιG h h' =>
      ⟨(hlin O ιD ιD' ιA ιA' ιG h h').1, fun a => hact _ _ ((hlin O ιD ιD' ιA ιA' ιG h h').2 a)⟩
  obtain ⟨w', g', r', ψ', t', s'⟩ := UnifUniq.exists_transport hF (fun (F : D'.toPre.P.A.left ⟶ D.toPre.P.A.left)
    (w : LB.Iso D'.toPre.P.L (D.toPre.P.L.pull F)) => w.IsGen ∧
      PMaps w (K := PUnit) (fun _ => eSec D'.toPre.P.A) (fun _ => eSec D.toPre.P.A) (fun _ => 1)
        D'.toPre.rig D.toPre.rig (𝟙 _) ∧
      (∀ x, PMaps w (K := PUnit) (fun _ => D'.toPre.xK x) (fun _ => D.toPre.xK (xe x)) (fun _ => -1)
        (D'.toPre.psi x) (D.toPre.psi (xe x)) (𝟙 _)) ∧
      (∀ (n : ℕ) (x : D'.toPre.X), PMaps w (D'.toPre.Oφ (U'.gt n).pG x) (D.toPre.Oφ (U.gt n).pG (xe x)) Oinvε
        ((U'.gt n).t x) ((U.gt n).t (xe x)) (𝟙 _)) ∧
      ∀ (n : ℕ) (z : (thickObj R I n G).left) (jM : D.toPre.P.L.ι) (jM' : D'.toPre.P.L.ι) (jL : U.LG.L.ι)
        (jL' : U'.LG.L.ι), (U.gt n).pG.left z ∈ D.toPre.P.L.U jM → (U'.gt n).pG.left z ∈ D'.toPre.P.L.U jM' →
        (fstG I n G).left z ∈ U.LG.L.U jL → (fstG I n G).left z ∈ U'.LG.L.U jL' →
        gw w (𝟙 _ ≫ (U'.gt n).pG.left) z jM jM' * gw (U'.w n) (𝟙 _) z jM' (fun _ => jL') =
          gw (U.w n) (𝟙 _) z jM (fun _ => jL) * gv wL (𝟙 _ ≫ (fstG I n G).left) z jL jL') w
    ⟨hΦ.1, hrig, hψ, fun n x => ((hc₂ n).2 x).2, fun n z jM jM' jL jL' h₁ h₂ h₃ h₄ =>
      ((hΦ.2 n).2 _ (𝟙 _) z jM jM' jL jL' h₁ h₂ h₃ h₄).trans
        (congrArg (_ * ·) (gw_isoPullId wL rfl _ z jL jL' h₃ h₄))⟩
  have hp : ∀ n : ℕ, (U'.gt n).pG.left ≫ e.hom.left ≫ pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)) =
      (U.gt n).pG.left := fun n => (congrArg (_ ≫ ·) hF).trans (hΦ.2 n).1
  have hO : ∀ (n : ℕ) (x : D'.toPre.X) (k : Fin 4), D'.toPre.Oφ ((U'.gt n).pG) x k ≫ e.hom.left ≫
      pullback.fst D.toPre.P.A.hom (specOf (RingHom.id R)) = 𝟙 _ ≫ D.toPre.Oφ ((U.gt n).pG) (xe x) k :=
    fun n x k => (congrArg (_ ≫ ·) hF).trans (((hc₂ n).2 x).1 k)
  obtain ⟨W, hW, ⟨ψW⟩⟩ := psiOnExists R I hR D
  obtain ⟨hD, e₁, e₂, e₃⟩ := UnifUniq.exists_isPullDeg_id D.toPre D'.toPre W hW ψW e me w' g'
    ((congrArg (_ ≫ ·) hF).trans hE) r' xe (fun x => (congrArg (_ ≫ ·) hF).trans (hc₁' x)) ψ'
  subst e₁ e₃
  obtain rfl := eq_of_heq e₂
  refine ⟨hD, fun n => ⟨hp n, fun x => ⟨hO n x, ?_⟩,
    fun jM jM' jL' jL => res_eq_of_gm fun y hy => ?_⟩, hlin'⟩
  · exact (maps_iff hD.w _ _ _ _ _ (𝟙 _) _ (GeneratorPullback.pullAlong_le D.toPre.P.L _ _ _ _ (hO n x))
      (fun _ => rfl)).2 (t' n x)
  · have H := s' n y (jM PUnit.unit) jM' jL jL' (mem_pull.1 hy.1.2.1) (mem_pull.1 hy.1.1.2.1) hy.2.1 hy.2.2
    exact (congrArg₂ (· * ·) (gm_pull (𝟙 _) _ y _ hy.1.1.1 _) rfl).trans
      (H.trans (congrArg₂ (· * ·) rfl (gm_pull (𝟙 _) _ y _ hy.2 _).symm))
end GlobalTheory
