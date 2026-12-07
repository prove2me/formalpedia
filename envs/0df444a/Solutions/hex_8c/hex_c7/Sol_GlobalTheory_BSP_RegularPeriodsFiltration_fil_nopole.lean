-- Prove2me | solution 1 for GlobalTheory.BSP.RegularPeriodsFiltration.fil_nopole
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:23:59.78152+00:00
-- url     : https://prove2.me/submissions/eb52ccdd-c130-4db9-b437-57c031a81028

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_0d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeDiscPeriodDataOfAcrisPeriods
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBoundedStatement
import Definitions.hex_9d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisFilDvdEisensteinPowOnDiscStatement
import Definitions.hex_01.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisDiscRingHomExtOfAinfStatement
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsDataStatement
import Definitions.hex_53.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPowStatement
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_c8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlusStatement
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
import Definitions.hex_ff.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableSeedOfAcrisPeriods
import Theorems.hex_a4.hex_07.Thm_GlobalTheory_BSP_RegularPeriodsFiltration_mul_comm_of_regular
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_db.hex_5a.Thm_GlobalTheory_BSP_SeedAsm_map_smul_hom
import Theorems.hex_34.hex_5f.Thm_GlobalTheory_BSP_WDiv_Div_zero
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_2d.hex_74.Thm_GlobalTheory_Decompl_Near_zero
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_29.hex_0e.Thm_GlobalTheory_T_bdRPlus_filtration_eq_fontaineXi_pow
import Theorems.hex_c9.hex_5a.Thm_GlobalTheory_T_canonicalAcrisToBdRPlus_unique_equivariant_approx
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_T_fontaine_t_isUnit_bcris_and_uniformizer_bdRPlus
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_T_isPrimitiveTiltedRootOfUnity_localPeriodRingsData
import Theorems.hex_ab.hex_f2.Thm_GlobalTheory_T_thetaBdRPlus_surjective_ker_units_equivariant
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_35.hex_15.Thm_P2M_GlobalTheory_MemLoc_FilLaws__Dp_mem_FilP_2b3f322ce07b
import Theorems.hex_07.hex_55.Thm_P2M_GlobalTheory_MemLoc_FilLaws__Dp_xi_122d5720bb5d
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.RegularPeriodsFiltration
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.BSP.RegularPeriodsFiltration
theorem _root_.solution (C : Core l) {d N k₀ : ℕ} (g : GQ l) (R Z Z' XA X'A κm : Matrix (Fin d) (Fin d) (Per.Acris l))
    (hZZ : Z * Z' = C.t ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) (Per.Acris l)))
    (hg : (C.t ^ N * (l : Per.Acris l) ^ k₀) • (R * Z.map (sigA g)) = sigA g C.t ^ N • (Z * κm))
    (hf1 : ∀ i j, C.j ((Z * XA) i j) ∈ Per.FilP l (2 * N))
    (hf2 : ∀ i j, C.j ((X'A * Z') i j) ∈ Per.FilP l (2 * N)) :
    ∀ i j, C.j ((X'A * κm * XA.map (sigA g)) i j) ∈ Per.FilP l (2 * N) := by
  have he := GlobalTheory.T.isPrimitiveTiltedRootOfUnity_localPeriodRingsData l C
  obtain ⟨hfil, hreg, -, -⟩ := GlobalTheory.T.bdRPlus_filtration_eq_fontaineXi_pow l C.ε he
  obtain ⟨-, hker, hunit, -, -⟩ := GlobalTheory.T.thetaBdRPlus_surjective_ker_units_equivariant l
  obtain ⟨-, ht1, ht2, -⟩ := GlobalTheory.T.fontaine_t_isUnit_bcris_and_uniformizer_bdRPlus l C
  obtain ⟨-, hjσ, -⟩ := GlobalTheory.T.canonicalAcrisToBdRPlus_unique_equivariant_approx l C.j C.j_cris
  set ξ := aDp l (xi C.ε) with hξ
  obtain ⟨u, hu⟩ := (hfil 1 _).1 ht1
  rw [pow_one] at hu
  have huu : IsUnit u := hunit u fun h0 => ht2 (by
    obtain ⟨v, hv⟩ := (hfil 1 u).1 ((hker u).1 h0)
    exact (hfil 2 _).2 ⟨v, by rw [hu, hv]; ring⟩)
  obtain ⟨ui, hui⟩ := huu.exists_right_inv
  obtain ⟨c, c', hc, hcc'⟩ := GlobalTheory.MemLoc.FilLaws.σDp_xi C.ε he g
  have hregn : ∀ (n : ℕ) (y : Per.BdRp l), ξ ^ n * y = 0 → y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; exact ih y (hreg _ (by rw [← mul_assoc, ← pow_succ']; exact hy))
  have hσt : Per.σDp g (C.j C.t) = ξ * (c * Per.σDp g u) := by rw [hu, map_mul, hc, mul_assoc]

  have hJZZ : Z.map C.j * Z'.map C.j = C.j C.t ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) (Per.BdRp l)) := by
    have := congrArg (Matrix.map · C.j) hZZ
    simp only [Matrix.map_mul, GlobalTheory.BSP.SeedAsm.map_smul_hom, Matrix.map_one _ (map_zero _) (map_one _), map_pow] at this
    exact this
  have htreg : ∀ y, C.j C.t ^ (2 * N) * y = 0 → y = 0 := fun y hy => by
    have h3 : ξ ^ (2 * N) * (u ^ (2 * N) * y) = 0 := by rw [← mul_assoc, ← mul_pow, ← hu]; exact hy
    have h4 := hregn _ _ h3
    have h5 : (ui ^ (2 * N) * u ^ (2 * N)) * y = 0 := by rw [mul_assoc, h4, mul_zero]
    rwa [← mul_pow, mul_comm ui, hui, one_pow, one_mul] at h5
  have hJZ'Z := mul_comm_of_regular htreg hJZZ
  have hσZ : (Z.map (sigA g)).map C.j = (Z.map C.j).map (Per.σDp g) := by
    ext i j; simp only [Matrix.map_apply]; exact hjσ g _
  have hσX : (XA.map (sigA g)).map C.j = (XA.map C.j).map (Per.σDp g) := by
    ext i j; simp only [Matrix.map_apply]; exact hjσ g _
  have eY : ∀ i j, C.j ((X'A * κm * XA.map (sigA g)) i j) =
      (X'A.map C.j * κm.map C.j * (XA.map C.j).map (Per.σDp g)) i j := fun i j => by
    rw [← Matrix.map_apply (f := C.j), Matrix.map_mul, Matrix.map_mul, hσX]
  have hgJ := congrArg (Matrix.map · C.j) hg
  simp only [Matrix.map_mul, GlobalTheory.BSP.SeedAsm.map_smul_hom, map_mul, map_pow, map_natCast, hσZ, hjσ] at hgJ

  set ZJ := Z.map C.j
  set Z'J := Z'.map C.j
  set XJ := XA.map C.j
  set X'J := X'A.map C.j
  set RJ := R.map C.j
  set κJ := κm.map C.j
  have key : (C.j C.t ^ N * (l : Per.BdRp l) ^ k₀) • (X'J * Z'J * RJ * (ZJ * XJ).map (Per.σDp g)) =
      (Per.σDp g (C.j C.t) ^ N * C.j C.t ^ (2 * N)) • (X'J * κJ * XJ.map (Per.σDp g)) := by
    have e1 : X'J * Z'J * ((C.j C.t ^ N * (l : Per.BdRp l) ^ k₀) • (RJ * ZJ.map (Per.σDp g))) * XJ.map (Per.σDp g) =
        X'J * Z'J * (Per.σDp g (C.j C.t) ^ N • (ZJ * κJ)) * XJ.map (Per.σDp g) := by rw [hgJ]
    rw [Matrix.map_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at e1 ⊢
    rw [e1, ← Matrix.mul_assoc Z'J ZJ, hJZ'Z, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
  have hA : ∀ a b, ξ ^ (2 * N) ∣ ((X'A * Z').map C.j) a b := fun a b => (hfil _ _).1 (hf2 a b)
  have hB : ∀ a b, ξ ^ (2 * N) ∣ ((ZJ * XJ).map (Per.σDp g)) a b := fun a b => by
    have e : ((ZJ * XJ).map (Per.σDp g)) a b = Per.σDp g (C.j ((Z * XA) a b)) := by
      show Per.σDp g ((Z.map C.j * XA.map C.j) a b) = _
      rw [← Matrix.map_mul]; rfl
    rw [e]
    exact (hfil _ _).1 (GlobalTheory.MemLoc.FilLaws.σDp_mem_FilP g _ _ (hf1 a b))
  choose A0 hA0 using hA
  choose B0 hB0 using hB
  have eA : X'J * Z'J = ξ ^ (2 * N) • Matrix.of A0 := by
    show X'A.map C.j * Z'.map C.j = _
    rw [← Matrix.map_mul]; ext a b; exact hA0 a b
  have eB : (ZJ * XJ).map (Per.σDp g) = ξ ^ (2 * N) • Matrix.of B0 := by
    ext a b; exact hB0 a b
  rw [eA, eB] at key
  intro i j
  have key2 := congrFun (congrFun key i) j
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] at key2
  rw [hσt, hu] at key2
  rw [eY, hfil]
  set Y := (X'J * κJ * XJ.map (Per.σDp g)) i j
  set P := (Matrix.of A0 * RJ * Matrix.of B0) i j
  have hσu : Per.σDp g u * Per.σDp g ui = 1 := by rw [← map_mul, hui, map_one]
  set v := (c * Per.σDp g u) ^ N * u ^ (2 * N)
  set v' := (c' * Per.σDp g ui) ^ N * ui ^ (2 * N)
  have hvv : v * v' = 1 := by
    rw [show v * v' = (c * c') ^ N * (Per.σDp g u * Per.σDp g ui) ^ N * (u * ui) ^ (2 * N) by ring, hcc', hσu, hui]
    simp
  refine ⟨u ^ N * (l : Per.BdRp l) ^ k₀ * P * v', ?_⟩
  have h0 : ξ ^ (3 * N) * (v * (Y - ξ ^ (2 * N) * (u ^ N * (l : Per.BdRp l) ^ k₀ * P * v'))) = 0 := by
    linear_combination (-1 : Per.BdRp l) * key2 - (ξ ^ (5 * N) * u ^ N * (l : Per.BdRp l) ^ k₀ * P) * hvv
  have h1 := hregn _ _ h0
  have h2 : Y - ξ ^ (2 * N) * (u ^ N * (l : Per.BdRp l) ^ k₀ * P * v') = 0 := by
    linear_combination v' * h1 - (Y - ξ ^ (2 * N) * (u ^ N * (l : Per.BdRp l) ^ k₀ * P * v')) * hvv
  linear_combination h2
end GlobalTheory.BSP.RegularPeriodsFiltration
