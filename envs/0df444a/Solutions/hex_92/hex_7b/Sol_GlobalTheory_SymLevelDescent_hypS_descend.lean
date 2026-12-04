-- Prove2me | solution 1 for GlobalTheory.SymLevelDescent.hypS_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:48.612156+00:00
-- url     : https://prove2.me/submissions/17a87547-e397-49b3-9501-ef681a2599c5

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_e3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelObjectDescendsFgSubfield
import Definitions.hex_5f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleTrivialIsoDescendField
import Definitions.hex_1a.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymmetryHypothesisSpreadFromGenericFibre
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPrimitiveRootUnitOnIff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_14.hex_c7.Thm_GlobalTheory_FieldBaseChange_epi_and_isMonHom_iff
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_16.hex_96.Thm_GlobalTheory_SymSpread_isPullback_square
import Theorems.hex_33.hex_52.Thm_GlobalTheory_SymSpread_lbIso_cube
import Theorems.hex_63.hex_b0.Thm_GlobalTheory_SymSpread_pushPt_comp
import Theorems.hex_b4.hex_12.Thm_GlobalTheory_ThetaDescent_preHom_injective
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bf.hex_60.Thm_GlobalTheory_lb_gen_iso_descend_field
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SymLevelDescent
open GlobalTheory.ThetaDescent
namespace GlobalTheory.SymLevelDescent
theorem _root_.solution {K₀ K : Type} [Field K₀] [Field K] (i : K₀ →+* K) {A₀ : Over (Sp K₀)} {A : Over (Sp K)}
    [GrpObj A₀] [IsCommMonObj A₀] [GrpObj A] [IsCommMonObj A] (hA : IsAbelianScheme A₀) {φ : A.left ⟶ A₀.left}
    (h : IsGrpPullback A A₀ (spMap i) φ) {L₀ : LB A₀.left} {L : LB A.left} (hL₀ : L₀.IsLB) (hL : L.IsLB)
    (hb : LBIso L (L₀.pull φ)) {w wd : A ⟶ A} {w₀ wd₀ : A₀ ⟶ A₀} (e : φ ≫ w₀.left = w.left ≫ φ)
    (ed : φ ≫ wd₀.left = wd.left ≫ φ) (hw : IsMonHom w) (hwd : IsMonHom wd) (hs : w * wd = 𝟙 A)
    (hp : LBIso L (cubeLB A ![𝟙 A, w] L))
    (ha : LBIso (cubeLB A ![fst A A ≫ w, snd A A] L) (cubeLB A ![fst A A, snd A A ≫ wd] L)) :
    GlobalTheory.ZH.HypS A₀ L₀ := by
  have F := GlobalTheory.FieldBaseChange.epi_and_isMonHom_iff K₀ K i
  have pa := fun {T : Over (Sp K)} (x : T ⟶ A) => GlobalTheory.SymSpread.pushPt_comp h e x
  have pd := fun {T : Over (Sp K)} (x : T ⟶ A) => GlobalTheory.SymSpread.pushPt_comp h ed x
  have hc : ∀ {T : Over (Sp K)} {n : ℕ} (x : Fin n → (T ⟶ A)), (cubeLB A x L).IsLB :=
    fun x => DVR.linComb_isLB _ hL _ _
  have hc₀ : ∀ {T : Over (Sp K₀)} {n : ℕ} (x : Fin n → (T ⟶ A₀)), (cubeLB A₀ x L₀).IsLB :=
    fun x => DVR.linComb_isLB _ hL₀ _ _
  refine ⟨w₀, wd₀, (F.2 A₀ A₀ A A φ φ w₀ w h h e).1 hw, (F.2 A₀ A₀ A A φ φ wd₀ wd h h ed).1 hwd, ?_, ?_, ?_⟩
  · let U := pushPt h.1.w (𝟙 A)
    have hU : U.left = φ := Category.id_comp _
    haveI : Epi U.left := hU ▸ (F.1 _ _ _ _ φ h.1).1
    apply preHom_injective U
    have b : pushPt h.1.w (w * wd) = pushPt h.1.w w * pushPt h.1.w wd := map_mul (pushHom h A) _ _
    have c := pa (𝟙 A)
    have d := pd (𝟙 A)
    rw [Category.id_comp] at c d
    rw [hs, c, d, ← MonObj.comp_mul] at b
    exact b.symm.trans (Category.comp_id _).symm
  · let U := pushPt h.1.w (𝟙 A)
    have hU : U.left = φ := Category.id_comp _
    have h₁ := GlobalTheory.SymSpread.lbIso_cube h hL₀ hL hb ![𝟙 A₀, w₀] ![𝟙 A, w] U (fun i => by
      fin_cases i
      · simp [U]
      · exact (congrArg (pushPt h.1.w) (Category.id_comp _).symm).trans (pa _))
    rw [hU] at h₁
    refine (lb_gen_iso_descend_field K₀ K i _ _ A₀.hom A.hom φ hA.smooth hA.proper hA.geomConnected h.1).2 _ _ hL₀
      (hc₀ _) ?_
    exact LBIso.trans (pull_isLB hL₀ _) hL (pull_isLB (hc₀ _) _) hb.symm
      (LBIso.trans hL (hc _) (pull_isLB (hc₀ _) _) hp h₁)
  · have A₂ := AbelianSchemeGerms.isAbelianScheme_tensor A₀ A₀ hA hA
    let U := lift (pushPt h.1.w (fst A A)) (pushPt h.1.w (snd A A))
    have h₁ := GlobalTheory.SymSpread.lbIso_cube h hL₀ hL hb ![fst A₀ A₀ ≫ w₀, snd A₀ A₀] ![fst A A ≫ w, snd A A] U (fun i => by
      fin_cases i
      · exact (pa _).trans (by simp [U])
      · simp [U])
    have h₂ := GlobalTheory.SymSpread.lbIso_cube h hL₀ hL hb ![fst A₀ A₀, snd A₀ A₀ ≫ wd₀] ![fst A A, snd A A ≫ wd] U (fun i => by
      fin_cases i
      · simp [U]
      · exact (pd _).trans (by simp [U]))
    refine (lb_gen_iso_descend_field K₀ K i _ _ (A₀ ⊗ A₀).hom (A ⊗ A).hom U.left A₂.smooth A₂.proper A₂.geomConnected
      (GlobalTheory.SymSpread.isPullback_square h)).2 _ _ (hc₀ _) (hc₀ _) ?_
    exact LBIso.trans (pull_isLB (hc₀ _) _) (hc _) (pull_isLB (hc₀ _) _) h₁.symm
      (LBIso.trans (hc _) (hc _) (pull_isLB (hc₀ _) _) ha h₂)
end GlobalTheory.SymLevelDescent
