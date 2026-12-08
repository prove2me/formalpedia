-- Prove2me | solution 1 for GlobalTheory.MiTop.TailColumnRecursion.pos_0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:06:56.983938+00:00
-- url     : https://prove2.me/submissions/8f638912-4fa0-4fe2-a1df-b63273864a3e

import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsIntegralPendingObjectSymmetricFormsLevel
import Definitions.hex_8f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdmissiblePeriodZeroOfClassPeriodDecompositionAl
import Definitions.hex_a3.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReferenceTupleFamilyPeriodEqPeriod
import Theorems.hex_ec.hex_a5.Thm_GlobalTheory_MiTop_TailColumnRecursion_pos_core
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_4f.hex_b3.Thm_GlobalTheory_PerRed_eW_rep_o
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_71.hex_af.Thm_P2M_GlobalTheory_PerRed_exists_orthonormal_frame__8e51303abb90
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
open scoped InnerProductSpace TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.DivisionValues Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField IsDedekindDomain
open Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowDict Formalism.L2.SG.PoincareInHH.PoincareSetting
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.MiS GlobalTheory.Core.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MiTop GlobalTheory.SeeSaw GlobalTheory.Fam ValuativeRel IsLocalRing GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.MiTop GlobalTheory.MiTop.TailColumnRecursion
open Classical
open Formalism.L2.Forms GlobalTheory.Core.Rk.Top Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR.Lev
variable {D : D7}
namespace GlobalTheory.MiTop.TailColumnRecursion
theorem _root_.solution {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} (T : FormsTiedSym D u Ch chOf) :
    ∀ z ∈ (D.fm u).ptC, (D.fm u).ipP z z = 0 → z = 0 := by
  intro z hz h0
  obtain ⟨o, ho⟩ := GlobalTheory.PerRed.exists_orthonormal_frame₂ D
  choose P hP hPe using GlobalTheory.PerRed.eW_rep_o T o z hz
  have hN : ∀ c, Nat.card ((D.fm u).stabilizer₂ c) ≠ 0 := fun c => Nat.card_pos.ne'
  have hPz := pos_core (D.fm u).sg (fun c => Nat.card ((D.fm u).stabilizer₂ c)) hN P
    ((T.valP.ipP o ho z z P P hP hP hPe hPe).symm.trans h0)
  apply T.valP.eW.injective
  rw [map_zero]
  funext c
  rw [hPe c, hPz c, map_zero]
  rfl
end GlobalTheory.MiTop.TailColumnRecursion
