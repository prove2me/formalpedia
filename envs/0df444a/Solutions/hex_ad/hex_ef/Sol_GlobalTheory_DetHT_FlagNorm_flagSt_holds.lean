-- Prove2me | solution 1 for GlobalTheory.DetHT.FlagNorm.flagSt_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T06:50:15.346018+00:00
-- url     : https://prove2.me/submissions/be7b20ca-438a-4713-aa9b-96f9386cd4d7

import Mathlib
import Definitions.hex_fb.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducesPl
import Definitions.hex_cc.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoordinateSectionsOfWeight
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierLogHeightFormula
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_a8.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStatementHolds
import Theorems.hex_a6.hex_96.Thm_GlobalTheory_DetHT_FlagNorm_exists_place
import Theorems.hex_8d.hex_2b.Thm_GlobalTheory_DetHT_FlagNorm_adicAbv_le_one_iff
import Theorems.hex_8d.hex_d7.Thm_GlobalTheory_DetHT_FlagNorm_log_quot
import Theorems.hex_c1.hex_71.Thm_GlobalTheory_DetHT_FlagNorm_prod_flat
import Theorems.hex_40.hex_9f.Thm_GlobalTheory_DetHT_FlagNorm_sum_lgOf
import Theorems.hex_bf.hex_cb.Thm_GlobalTheory_DetHT_FlagNorm_exists_coord
import Theorems.hex_2f.hex_96.Thm_GlobalTheory_DetHT_FlagNorm_real_step
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f1.hex_66.Thm_GlobalTheory_CM_exists_coord
import Theorems.hex_a3.hex_67.Thm_GlobalTheory_CombInd_Tens_unitAt_prod
import Theorems.hex_19.hex_27.Thm_GlobalTheory_DatumCoord_exists_coord
import Theorems.hex_c4.hex_40.Thm_GlobalTheory_EllipticHom_exists_coord
import Theorems.hex_f2.hex_91.Thm_GlobalTheory_EquivDesc_exists_coord
import Theorems.hex_09.hex_f1.Thm_GlobalTheory_Ex_StepInh_exists_coord
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_23.hex_bb.Thm_GlobalTheory_LocM_MapComp_exists_coord
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_0e.hex_15.Thm_GlobalTheory_NormGlue_exists_coord
import Theorems.hex_42.hex_e1.Thm_GlobalTheory_OneBasis_UnitTerm_exists_coord
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_PELPeriod_exists_coord
import Theorems.hex_dc.hex_a6.Thm_GlobalTheory_PrimNorm_prod_flat
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_04.hex_bc.Thm_GlobalTheory_SectionsDescent_exists_coord
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_0a.hex_86.Thm_GlobalTheory_ShFam_Pad_LineTest_residueCharacteristic_prime
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_ce.hex_e7.Thm_GlobalTheory_ShFam_Pad_ioOf_le_one_iff
import Theorems.hex_d3.hex_e6.Thm_GlobalTheory_ShFam_Pad_log_w_eq
import Theorems.hex_05.hex_8b.Thm_GlobalTheory_ShFam_Pad_residueCharacteristic_mem
import Theorems.hex_36.hex_84.Thm_GlobalTheory_ShFam_Pad_residueCharacteristic_prime
import Theorems.hex_6d.hex_41.Thm_GlobalTheory_ShFam_Spread_exists_coord
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_87.hex_92.Thm_GlobalTheory_TransferCompare_exists_place
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_12.hex_99.Thm_GlobalTheory_ZH_PowSec_Reg_mem_O
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_49.hex_ce.Thm_GlobalTheory_ZJ_Core_exists_coord
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d2.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_T0_LocAt_unitAt_prod
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.Toroidal
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam.Descent
open GlobalTheory GlobalTheory.DetHT GlobalTheory.DetHT.FlagNorm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
variable {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
namespace GlobalTheory.DetHT.FlagNorm
theorem _root_.solution : FlagSt := by
  intro E _ _ _ H Dw l Xo c Z F _ _ e Y Zc τ f hf hZ hD N hN a R v ha
  subst hN
  have hp := residueCharacteristic_prime v
  letI := Fact.mk hp
  obtain ⟨la, hla⟩ := exists_place e.symm v
  obtain ⟨ρ₀, hρ⟩ := exists_coord Y Zc τ hf hZ hD la (resP v)
  refine ⟨(-Real.log (NumberField.HeightOneSpectrum.adicAbv F v (resP v)) / Real.log (resP v)) *
    (ρ₀ - Dw.p * (vDiff E (resP v) * Real.log (resP v))), fun ε y hb => ?_⟩
  have hio := ioOf_le_one_iff (resP v) (residueCharacteristic_mem v) ε
  have hκ : NumberField.HeightOneSpectrum.adicAbv F v (resP v) = ε.w (resP v) := by rw [← ε.w_alg, map_natCast]
  obtain ⟨r, hr0, hr, hval⟩ := hρ (ioOf (resP v) ε)
    (fun b => (hio _).trans (by rw [ε.mem_O, ε.w_alg, adicAbv_le_one_iff, hla])) y hb
  rw [prod_flat _ τ a R] at hr
  obtain ⟨U, hU⟩ := log_quot y.1 ε.w _ _
    (fun i : Fin (Dw.p + Dw.q) => GlobalTheory.CombInd.Tens.unitAt_prod Y (rootSym Dw a R τ.1 i) (below y.1)) (Y.val f) r hr0 hr
  refine ⟨U, ?_⟩
  rw [sum_lgOf Y τ a R v hp ha ε y, hκ]
  exact real_step (hU.trans (log_w_eq (resP v) ε _ hio _)) hval
end GlobalTheory.DetHT.FlagNorm
