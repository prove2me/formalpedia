-- Prove2me | solution 1 for GlobalTheory.Mum.TensPol.exists_tensPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:03:05.696404+00:00
-- url     : https://prove2.me/submissions/67e48a71-d7b8-4a7c-b752-950ee4184432

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_16.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTensElliptic
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_43.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_W8AddTransposeEqE8
import Definitions.hex_fd.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowPolAV
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_5d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValPsiZero
import Definitions.hex_58.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLaws
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeConclusionIff
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_1a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorBundleRigidification
import Definitions.hex_d7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipallyPolarisedPowerUnimodularFormStatement
import Definitions.hex_f0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationDataPsiEvenStatement
import Definitions.hex_91.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationDataTauBimultiplicativeStatement
import Definitions.hex_cb.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationDataPsiPosTendstoZeroStatement
import Definitions.hex_27.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegDataTensorPosDefUnimodularForm
import Theorems.hex_6a.hex_b6.Thm_GlobalTheory_Mum_TensPol_rig_exists
import Theorems.hex_fc.hex_ef.Thm_GlobalTheory_Mum_TensPol_exists_psi
import Theorems.hex_21.hex_5f.Thm_GlobalTheory_Mum_TensPol_cpt_pr
import Theorems.hex_63.hex_6e.Thm_GlobalTheory_Mum_TensPol_cpt_add
import Theorems.hex_dc.hex_2d.Thm_GlobalTheory_Mum_TensPol_cpt_zero
import Theorems.hex_a7.hex_57.Thm_Formalism_IndefR_Cx_cpt_add
import Theorems.hex_6f.hex_1b.Thm_Formalism_L2_Host_TupTied_psi_gen
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_3f.hex_86.Thm_GlobalTheory_CoordToExt_c_add
import Theorems.hex_5c.hex_0c.Thm_GlobalTheory_CovTop_Inhab_exists_good
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_a2.hex_b8.Thm_GlobalTheory_FamIntAt_exists_psi
import Theorems.hex_67.hex_fd.Thm_GlobalTheory_FieldSize_RayDegree_exists_good
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_5c.hex_c1.Thm_GlobalTheory_GenSpread_exists_sym
import Theorems.hex_dd.hex_74.Thm_GlobalTheory_GradedPieces_Diag_refl
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_LabelsAgree_exists_good
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_5e.hex_c5.Thm_GlobalTheory_Mum_Canon_isLB
import Theorems.hex_3f.hex_36.Thm_GlobalTheory_Mum_SamePol_refl
import Theorems.hex_27.hex_d1.Thm_GlobalTheory_Mum_TensRig_rig_exists
import Theorems.hex_e2.hex_b9.Thm_GlobalTheory_Mum_TraitWit_exists_psi
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_18.hex_65.Thm_GlobalTheory_PolDeg_Data_val_tau_zero
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_03.hex_44.Thm_GlobalTheory_PsiSpread_Extends_cube
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_ce.hex_c2.Thm_GlobalTheory_SelfUnif_exists_sym
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_79.hex_8b.Thm_GlobalTheory_T_exists_principally_polarised_power_unimodular_form
import Theorems.hex_43.hex_f8.Thm_GlobalTheory_T_tensorDegenerationData_psi_even
import Theorems.hex_2c.hex_30.Thm_GlobalTheory_T_tensorDegenerationData_psi_pos_tendsto_zero
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_T_tensorDegenerationData_tau_bimultiplicative
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ba.hex_e3.Thm_GlobalTheory_ThetaSpecialise_exists_psi
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_86.hex_18.Thm_GlobalTheory_TorusConst_exists_good
import Theorems.hex_b2.hex_4b.Thm_GlobalTheory_TwistCompare_cube
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_bd.hex_94.Thm_GlobalTheory_lawsAndExpansions
import Theorems.hex_f0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_cpt_zero
import Theorems.hex_fe.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hsym
import Theorems.hex_13.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_good
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensPol
namespace GlobalTheory.Mum.TensPol
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], IsCN R → ∀ Q : Data R, Q.IsPos (maximalIdeal R) →
  ∀ {r : ℕ} (W : Matrix (Fin r) (Fin r) ℤ), ((W + W.transpose).map (Int.cast : ℤ → ℝ)).PosDef → IsUnit (W + W.transpose).det →
  ∃ (D' : DegData R (maximalIdeal R)) (pr : Fin r → (D'.toPre.P.A ⟶ Q.B)) (xe : D'.toPre.X ≃+ (Fin r → Q.X))
    (w : LB.Iso D'.toPre.P.L (LB.LinComb Q.M.L (tensφ pr) (tensε W))),
    (∀ i, IsMonHom (pr i)) ∧ Nonempty (IsLimit (Fan.mk D'.toPre.P.A pr)) ∧
    (∀ z i, D'.toPre.c z ≫ pr i = Q.c (xe z i)) ∧ w.IsGen ∧
    ∀ y z J J', Good Q.M.L z J → Good D'.toPre.P.L z J' →
      val (D'.toPre.psi y) (𝟙 _) z J' = gm (D'.toPre.xK y) z _ (w.s (fun k => J (D'.toPre.xK y ≫ tensφ pr k), J' (D'.toPre.xK y))) *
        ∏ i, ∏ j, val (Q.tau (xe y i) (xe y j)) (𝟙 _) z J ^ W i j := by
  intro R _ _ _ hR Q hQ r W hW hdet
  haveI : IsNoetherianRing R := hR.1
  obtain ⟨P', pr, hpr, ⟨lim⟩, ⟨w, hw⟩⟩ := GlobalTheory.T.exists_principally_polarised_power_unimodular_form R Q W hW hdet
  obtain ⟨sym, hsym, hsr⟩ := GlobalTheory.SelfUnif.exists_sym P'
  obtain ⟨rig, hrig, hrv⟩ := rig_exists Q.M.isLB W P'.isLB pr hpr w hw
  have hL : Laws := GlobalTheory.lawsAndExpansions.1.1
  have cub := (hL.cube _ P' ⟨P'.L, rig, P'.isLB, hrig⟩ rfl).1.some
  choose psi hpsi hpv using fun y : Fin r → Q.X =>
    exists_psi Q W P'.isLB pr hw (toUnit (TK R) ≫ cpt lim y) y (fun i => by rw [Category.assoc, cpt_pr])
  let D' : DegPre R :=
    { P := P'
      rig := rig
      rig_gen := hrig
      cub := cub
      sym := sym
      sym_gen := hsym
      sym_rig := hsr
      X := Fin r → Q.X
      c := cpt lim
      c_add := cpt_add hpr lim
      psi := psi
      psi_gen := hpsi }
  have hv : ∀ (y : D'.X) z J J', Good Q.M.L z J → Good D'.P.L z J' → val (D'.psi y) (𝟙 _) z J' =
      gm (D'.xK y) z _ (w.s (fun k => J (D'.xK y ≫ tensφ pr k), J' (D'.xK y))) *
        ∏ i, ∏ j, val (Q.tau ((AddEquiv.refl D'.X) y i) ((AddEquiv.refl D'.X) y j)) (𝟙 _) z J ^ W i j :=
    fun y z J J' hJ hJ' => hpv y z J J' hJ hJ'
  have hc : ∀ (y : D'.X) i, D'.c y ≫ pr i = Q.c ((AddEquiv.refl D'.X) y i) := fun y i => cpt_pr lim y i
  have h0 : ∀ (z : (TK R).left) (J' : ((TK R).left ⟶ D'.P.A.left) → D'.P.L.ι), Good D'.P.L z J' →
      val (D'.psi 0) (𝟙 _) z J' * val D'.rigK (𝟙 _) z J' = 1 := by
    intro z J' hJ'
    obtain ⟨J, hJ, -⟩ := exists_good Q.M.L Q.M.isLB z (K := PEmpty) PEmpty.elim PEmpty.elim
      (fun a => a.elim) (fun a => a.elim)
    have h1 := hpv 0 z J J' hJ hJ'
    have h2 := hrv z J J' hJ hJ'
    have hprod : (∏ i, ∏ j, val (Q.tau ((0 : Fin r → Q.X) i) ((0 : Fin r → Q.X) j)) (𝟙 _) z J ^ W i j) = 1 :=
      Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => by
        rw [show (0 : Fin r → Q.X) i = 0 from rfl, Q.val_tau_zero _ z J hJ, one_zpow]
    rw [hprod, _root_.mul_one] at h1
    show val (psi 0) (𝟙 _) z J' * val (LB.pullGen P'.L _ _ rig (toUnit (TK R)).left) (𝟙 _) z J' = 1
    rw [h1, _root_.mul_comm]
    have hz := cpt_zero hpr lim (Q := Q)
    revert h2
    generalize cpt lim 0 = x at hz ⊢
    subst hz
    exact id
  obtain ⟨hpos, htend⟩ := GlobalTheory.T.tensorDegenerationData_psi_pos_tendsto_zero R hR Q D' W pr hpr lim (AddEquiv.refl _) hc w hw hv hW hQ
  exact ⟨⟨D', GlobalTheory.T.tensorDegenerationData_psi_even R hR Q D' W pr hpr lim (AddEquiv.refl _) hc w hw hv,
    GlobalTheory.T.tensorDegenerationData_tau_bimultiplicative R hR Q D' W pr hpr lim (AddEquiv.refl _) hc w hw hv h0, hpos, htend⟩,
    pr, AddEquiv.refl _, w, hpr, ⟨lim⟩, hc, hw, hv⟩
end GlobalTheory.Mum.TensPol
