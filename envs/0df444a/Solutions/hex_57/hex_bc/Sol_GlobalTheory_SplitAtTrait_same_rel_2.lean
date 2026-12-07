-- Prove2me | solution 2 for GlobalTheory.SplitAtTrait.same_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:36:58.19501+00:00
-- url     : https://prove2.me/submissions/e21b0ff1-93c3-4f70-a002-b89b37b3e8ef

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_0f.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsIsoPairOfEq
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_3a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_44.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDVRResidueGaloisAutomorphismsStatement
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcDatumMatchLengthSymmPreimagesStatement
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusPointWithCharactersIffPullDegStatement
import Definitions.hex_56.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusExtensionDescentGaloisInvariantStatement
import Definitions.hex_c2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosedFibreSplitOfArcDataFiniteExtension
import Theorems.hex_43.hex_91.Thm_GlobalTheory_SplitAtTrait_pull_rel
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_MatchRigid_rigid
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_7a.hex_b4.Thm_GlobalTheory_T_arcDatumMatch_length_symm_preimages
import Theorems.hex_d9.hex_0a.Thm_GlobalTheory_TorsionMapInj_qkToAk_injective
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_b9.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_uwIso
import Theorems.hex_4c.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_uwMove
import Theorems.hex_07.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_witMove
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f0.hex_92.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_iso_pair_of_eq
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_4f.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isPullUnif_of_uniq
import Theorems.hex_84.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_qkPullExists
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id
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
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.SplitAtTrait
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
set_option maxHeartbeats 3200000
namespace GlobalTheory.SplitAtTrait
theorem _root_.solution (hL : Laws) (h2 : Laws2) (h4 : Laws4) (h5 : Laws5) (h6 : Laws6) {R : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {I : Ideal R} (hadm : AdmBase R I) {f : O' →+* R} {u : R}
    (hf : ∀ x, x ≠ 0 → IsUnit (f x)) (hu' : ¬ IsUnit u) {χ : Sp R ⟶ Y.X} (W W' : ArcWit Y a I f u χ)
    (y : Sp (FractionRing R) ⟶ Xo.XF c) (hy : y ≫ Y.j = jK R ≫ χ) (e : ℕ) {T : Scheme.{0}}
    (z : T ⟶ (thickObj R I e W.t.G).left) (z' : T ⟶ (thickObj R I e W'.t.G).left)
    (hz₁ : z ≫ (fstG I e W.t.G).left ≫ W.m.φ = z' ≫ (fstG I e W'.t.G).left ≫ W'.m.φ)
    (hz₂ : z ≫ (fstG I e W.t.G).left ≫ W.t.G.hom = z' ≫ (fstG I e W'.t.G).left ≫ W'.t.G.hom) :
    z ≫ (W.P.U.gt e).pG.left ≫ W.φ = z' ≫ (W'.P.U.gt e).pG.left ≫ W'.φ ∧
      ∀ s, TorPt (W.P.U.gt e) z W.e s ↔ TorPt (W'.P.U.gt e) z' W'.e s := by
  letI := H.starRing
  have hs := specOf_id R
  have hQ := qkPullExists hL.globalFns
  have hfi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    by_contra h0
    exact not_isUnit_zero (hx ▸ hf x h0)
  obtain ⟨ψ, hφ, hψ, hact, -⟩ := ArcWit.uwIso W W'
  obtain ⟨bc, D'', hD₂, U'', mod'', oD'', mbc, hbc, hLG, -, hPU₂, xl₂, el₂, lin'', -⟩ :=
    ArcWit.uwMove h4.unifBaseChange h5 hadm W W' ψ hφ hact
  obtain ⟨wL₀, -, g₀, -, m₀, -, -⟩ := exists_iso_pair_of_eq hLG
  obtain ⟨hD₁, hlev, holin⟩ := h6.unifUniq R I hadm W.P.D D'' W.P.A W'.P.A W.t.G W.t.semi W.P.U U'' wL₀ g₀ m₀
  obtain ⟨xl₁, el₁⟩ := holin (𝓞 E) W.P.oD oD'' W.P.oA W'.P.oA W.t.act.toRingAct W.P.lin lin''
  have mR : IsMonHom (Iso.refl W.t.G).hom := by show IsMonHom (𝟙 _); infer_instance
  obtain ⟨bc₀, mbc₀, hbc₀⟩ := grpPullback_iso ((isGrpPullback_of_iso (Iso.refl W.t.G)).congr hs.symm rfl)
    (isGrpPullback_pullback W.t.G (specOf (RingHom.id R)))
  have hbc₀' : bc₀.hom.left ≫ pullback.fst W.t.G.hom (specOf (RingHom.id R)) = 𝟙 _ := hbc₀
  have hPU₁ := isPullUnif_of_uniq W.P.U U'' hD₁ wL₀ g₀ m₀ hlev bc₀ hbc₀'
  obtain ⟨he₁, w₁, e₁, hxe₁, -, d1, d2, d3, d4, d5, d6⟩ :=
    ArcWit.witMove h5 hQ hadm W U'' oD'' bc₀ hD₁ hPU₁ xl₁ el₁
  obtain ⟨he₂, w₂, e₂, hxe₂, -, d1', d2', d3', d4', d5', d6'⟩ :=
    ArcWit.witMove h5 hQ hadm W' U'' oD'' bc hD₂ hPU₂ xl₂ el₂
  have M₁ : Match a f u D''.toPre oD'' _ he₁ w₁ e₁ :=
    ⟨d1, d2, d3, d4, d5, fun F _ _ _ _ uF h1 h2 => (d6 F uF h1 h2).1⟩
  have M₂ : Match a f u D''.toPre oD'' _ he₂ w₂ e₂ :=
    ⟨d1', d2', d3', d4', d5', fun F _ _ _ _ uF h1 h2 => (d6' F uF h1 h2).1⟩
  obtain ⟨hφe, hee, -⟩ := GlobalTheory.MatchRigid.rigid hL h2 E H D l c W₀ O' b a R f u hfi D''.toPre oD'' _ _ he₁ he₂ w₁ w₂ e₁ e₂
    D''.tau_bimult M₁ M₂ (GlobalTheory.T.arcDatumMatch_length_symm_preimages E H D l c _ _ O' b a R f u hf hu' D''.toPre oD'' _ _ he₁ he₂ w₁ w₂ e₁ e₂ M₁ M₂)
    (fun F _ _ _ _ uF hF hu v hv q₀ q₁ q₂ hq₀ hy₁ hy₂ hg₁ hg₂ => by
      have hn : 1 ≤ l.M := le_trans (by norm_num) l.three_le
      have hσ : (l.M = l.A ∧ ∃ v', HEq (a.eta v) (a.etaA v') ∧ Y.oF.eta v = Y.oF.etaA v') ∨
          (l.M = l.M ∧ ∃ v' ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
            HEq (a.eta v) (a.eta v') ∧ Y.oF.eta v = Y.oF.eta v') := Or.inr ⟨rfl, v, hv, HEq.rfl, rfl⟩
      have hyF : (jFK (R := R) F ≫ y) ≫ Y.j = jFK (R := R) F ≫ jK R ≫ χ := by
        rw [Category.assoc, hy]
      have hσw : (Y.oF.eta v).left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w (Y.oF.eta v)
      have hmw : Y.m.φ ≫ Y.t.G.hom = Y.oF.t.G.hom ≫ Y.jQ ≫ pullback.fst _ _ := Y.m.cart.1.w
      have hc0 : ((jFK (R := R) F ≫ y) ≫ (Y.oF.eta v).left ≫ Y.m.φ) ≫ Y.t.G.hom = (jFK (R := R) F ≫ jK R) ≫ χ := by
        simp only [Category.assoc]
        rw [hmw, reassoc_of% hσw]
        simpa only [Category.assoc, Model.j] using hyF
      have hz₀ := W.m.cart.1.lift_fst _ _ hc0
      have hz₀' := W.m.cart.1.lift_snd _ _ hc0
      let z₁ : TFK (R := R) F ⟶ (Over.pullback (jK R)).obj W.t.G :=
        Over.homMk (pullback.lift _ (jFK (R := R) F) hz₀') (pullback.lift_snd _ _ _)
      let x'' : TFK (R := R) F ⟶ W'.P.A.A := z₁ ≫ U''.gen.hom
      have hx₀ : x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R) = W.m.cart.1.lift _ _ hc0 := by
        have hgi : U''.gen.hom.left ≫ U''.gen.inv.left = 𝟙 _ := by
          rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
        show (z₁.left ≫ U''.gen.hom.left) ≫ _ = _
        rw [Category.assoc, ← Category.assoc U''.gen.hom.left, hgi, Category.id_comp]
        exact pullback.lift_fst _ _ _
      have A1 := (d6 F uF hF hu).2 _ hyF l.M _ _ hσ q₀ q₁ x'' hq₀ hy₁ hg₁ (by
        rw [show x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R) ≫ bc₀.hom.left ≫
            pullback.fst W.t.G.hom (specOf (RingHom.id R)) ≫ W.m.φ =
            (x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R)) ≫
              (bc₀.hom.left ≫ pullback.fst W.t.G.hom (specOf (RingHom.id R))) ≫ W.m.φ by
            simp only [Category.assoc], hx₀, hbc₀', Category.id_comp, hz₀])
      have A2 := (d6' F uF hF hu).2 _ hyF l.M _ _ hσ q₀ q₂ x'' hq₀ hy₂ hg₂ (by
        rw [show x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R) ≫ bc.hom.left ≫
            pullback.fst W'.t.G.hom (specOf (RingHom.id R)) ≫ W'.m.φ =
            (x''.left ≫ U''.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R)) ≫
              (bc.hom.left ≫ pullback.fst W'.t.G.hom (specOf (RingHom.id R))) ≫ W'.m.φ by
            simp only [Category.assoc], hx₀, hbc, hφ, hz₀])
      exact GlobalTheory.TorsionMapInj.qkToAk_injective hL h2 R _ hadm D'' W'.P.A W.t.G W.t.semi U'' F l.M hn q₁ q₂ x'' A1 A2)
  subst hee
  have hzψ : z ≫ (fstG I e W.t.G).left ≫ ψ.hom.left = z' ≫ (fstG I e W'.t.G).left := by
    apply W'.m.cart.1.hom_ext
    · have hφ' : ψ.hom.left ≫ W'.m.cm.F = W.m.φ := hφ
      simp only [Category.assoc, hφ']; exact hz₁
    · simp only [Category.assoc, Over.w ψ.hom]; exact hz₂
  obtain ⟨a₁, b₁⟩ := pull_rel hPU₁ e W.e e₁.toEquiv hxe₁ z z (by rw [hbc₀']; exact congrArg _ (Category.comp_id _))
  obtain ⟨a₂, b₂⟩ := pull_rel hPU₂ e W'.e e₁.toEquiv hxe₂ z z' (by rw [hbc]; exact hzψ)
  refine ⟨?_, fun s => (b₁ s).symm.trans (b₂ s)⟩
  have k := congrArg (z ≫ (U''.gt e).pG.left ≫ ·) hφe
  simp only [Category.assoc] at k
  rw [← reassoc_of% a₁, ← reassoc_of% a₂]
  exact k
end GlobalTheory.SplitAtTrait
