-- Prove2me | solution 1 for GlobalTheory.Mem.Top.Bl.TrueLocal.isLocalFamily_stages
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T08:04:56.983591+00:00
-- url     : https://prove2.me/submissions/97bcfc5a-0c7c-4c53-a513-fe202a34a77a

import Mathlib
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WithTrue
import Definitions.hex_97.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRecGOfIsLocalFamily
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLayerConditionsTrueColumnsLaterStages
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullHermitianColumnsTrueColumnsStatement
import Definitions.hex_92.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdditiveCharacterTypePrimesValuesCoefficientFielStatement
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolumeStatement
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Joints
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGIs
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TrueLocal
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob GlobalTheory.Mem.TruePeriods GlobalTheory.Mem.PeriodTie
open Formalism.MainNotions.G Formalism.L2.G IsDedekindDomain Formalism.UG Formalism.L2.Forms GlobalTheory.Mem.ConcreteRecord GlobalTheory.Mem.Top.ColOwe GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
attribute [local instance] Formalism.BasicNotions.factResChar Formalism.BasicNotions.Host.cmStar
variable {B : Base} {C : Cols B}
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.Top.Bl.TrueLocal
private theorem p2m_f1 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.R (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.R (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f2 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.host (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.host (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f3 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.sp (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.sp (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f7 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.eTau (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.eTau (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f8 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hc (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hc (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f9 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.wordFin (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.wordFin (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f10 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.u₀ (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.u₀ (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f11 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hcW (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hcW (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f12 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hcW_base (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hcW_base (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f13 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hcW_v (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hcW_v (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f14 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hcW_b (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hcW_b (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f15 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hcW_e (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hcW_e (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f16 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hcW_first (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hcW_first (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f17 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hcW_last (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hcW_last (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f18 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.mem (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.mem (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f19 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.nfLL (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.nfLL (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f20 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.starLL (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.starLL (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f21 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.tcLL (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.tcLL (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f22 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.galLL (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.galLL (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f23 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.starLL_cx (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.starLL_cx (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f26 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.embE (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.embE (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f27 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.embE_φ₀ (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.embE_φ₀ (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f28 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.conjF (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.conjF (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f29 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.conjF_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.conjF_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f30 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.embE_conj (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.embE_conj (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f31 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.LL0 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.LL0 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f32 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.hostField_le_fixedField (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.hostField_le_fixedField (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f33 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.O_int (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.O_int (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f34 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.O_contains (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.O_contains (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f35 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.plEq (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.plEq (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f36 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.val_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.val_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f37 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.ram_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.ram_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f38 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.conj_val (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.conj_val (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f39 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.T_level (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.T_level (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f40 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.T_norm (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.T_norm (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f41 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.sp_T (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.sp_T (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f42 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.cOf (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.cOf (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f43 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.cOf_ne (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.cOf_ne (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f44 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.cOf_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.cOf_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f45 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.T_win (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.T_win (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f46 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.GamP_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.GamP_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f47 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.T_ne_pde (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.T_ne_pde (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f48 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.Dstar_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.Dstar_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f49 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.clsLat (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.clsLat (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f50 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.clsLat_lat (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.clsLat_lat (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f56 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.chTw (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.chTw (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f57 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.memberColumns_twistedChain_base (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.memberColumns_twistedChain_base (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f58 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.e0Tw (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.e0Tw (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f59 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.PTw (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.PTw (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f68 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.Dt (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.Dt (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f69 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.instDt (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.instDt (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f70 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.detCls (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.detCls (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f71 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.muTil (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.muTil (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f72 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.chiD (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.chiD (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f73 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.UO (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.UO (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f74 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.chiD_UO (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.chiD_UO (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f75 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.e1Dt (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.e1Dt (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f76 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.rest_detCharacter_on_unitary_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.rest_detCharacter_on_unitary_eq (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f77 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.relDet (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.relDet (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f78 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.relDet_self (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.relDet_self (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f79 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.relDet_mul (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.relDet_mul (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f80 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.relDet_smul (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.relDet_smul (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f81 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.rhoDet_eq_inv_muTilde_chiD_pow (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.rhoDet_eq_inv_muTilde_chiD_pow (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f82 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.rhoDetPrime_eq_muTilde_mul_chi_pow (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.rhoDetPrime_eq_muTilde_mul_chi_pow (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f114 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.fm (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.fm (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f141 (Z Z' : Later B C) : @Formalism.BasicNotions.D7.Y_sigval (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.D7.Y_sigval (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_f142 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.LL _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.LL _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f143 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.instLL _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.instLL _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f144 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.embLL _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.embLL _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f145 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.places _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.places _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f146 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.O _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.O _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f147 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.instO _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.instO _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f148 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.OtoLL _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.OtoLL _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f149 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.Tau _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.Tau _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f150 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.instTau _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.instTau _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f151 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.card_Tau _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.card_Tau _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f152 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.Tup _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.Tup _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f153 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.mu0 _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.mu0 _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f154 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.muStar _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.muStar _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f155 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.muStar' _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.muStar' _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f182 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.Dstar _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.Dstar _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f198 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.restRowsFiniteGroupCard _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.restRowsFiniteGroupCard _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f199 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.restRowsFiniteGroupCard_pos _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.restRowsFiniteGroupCard_pos _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_f200 (Z Z' : Later B C) : @Formalism.BasicNotions.Rows.Data.Word _ (GlobalTheory.Mem.Top.ColOwe.recOf Z).what₂ = @Formalism.BasicNotions.Rows.Data.Word _ (GlobalTheory.Mem.Top.ColOwe.recOf Z').what₂ := rfl
private theorem p2m_tau (Z Z' : Later B C) : @tauRec (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @tauRec (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_hP (Z Z' : Later B C) : Formalism.MainNotions.G.hP (GlobalTheory.Mem.Top.ColOwe.recOf Z) = Formalism.MainNotions.G.hP (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_p20 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_20 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.ColOwe.forms0Re._proof_1 _ _ Z' := rfl
private theorem p2m_q1 (Z Z' : Later B C) : @Formalism.BasicNotions.LevelData._proof_1 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.LevelData._proof_1 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q2 (Z Z' : Later B C) : @Formalism.BasicNotions.LevelData._proof_2 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.LevelData._proof_2 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q3 (Z Z' : Later B C) : @Formalism.MainNotions.OrbitPlaces.instFactRes (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.MainNotions.OrbitPlaces.instFactRes (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q4 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_1 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_1 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q5 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_2 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_2 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q6 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_3 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_3 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q7 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_4 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_4 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q8 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_5 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_5 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q9 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_6 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_6 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q10 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_9 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_9 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q11 (Z Z' : Later B C) : @Formalism.L2.G.KfRec._proof_1 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.KfRec._proof_1 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q12 (Z Z' : Later B C) : @Formalism.L2.G.KfRec._proof_2 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.KfRec._proof_2 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q13 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_10 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_10 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q14 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_11 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_11 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q15 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_12 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_12 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q16 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_14 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_14 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q17 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_15 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_15 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q18 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_16 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_16 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q19 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_17 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_17 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q20 (Z Z' : Later B C) : @Formalism.BasicNotions.factResChar (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.BasicNotions.factResChar (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q21 (Z Z' : Later B C) : @Formalism.L2.G.locPackC._proof_3 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.locPackC._proof_3 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q22 (Z Z' : Later B C) : @Formalism.L2.G.locPackC._proof_6 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.locPackC._proof_6 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q23 (Z Z' : Later B C) : @Formalism.L2.G.locPackC._proof_7 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.locPackC._proof_7 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q24 (Z Z' : Later B C) : @Formalism.L2.G.locPackC._proof_8 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.locPackC._proof_8 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q25 (Z Z' : Later B C) : @Formalism.L2.G.locPackC._proof_11 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.locPackC._proof_11 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q26 (Z Z' : Later B C) : @Formalism.L2.G.locPackC._proof_13 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.locPackC._proof_13 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q27 (Z Z' : Later B C) : @Formalism.L2.G.locPackC._proof_14 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.locPackC._proof_14 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q28 (Z Z' : Later B C) : @Formalism.L2.G.locPackC._proof_15 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.locPackC._proof_15 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q29 (Z Z' : Later B C) : @Formalism.L2.G.LocPack.gat._proof_1 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.LocPack.gat._proof_1 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q30 (Z Z' : Later B C) : @Formalism.L2.G.LocPack.gat._proof_2 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @Formalism.L2.G.LocPack.gat._proof_2 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q31 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_18 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_18 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q32 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_19 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_19 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q33 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_21 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_21 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_q34 (Z Z' : Later B C) : @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_22 (GlobalTheory.Mem.Top.ColOwe.recOf Z) = @GlobalTheory.Mem.Top.Bl.TrueLocal.IsLocalFamily._proof_22 (GlobalTheory.Mem.Top.ColOwe.recOf Z') := rfl
private theorem p2m_zero (p n : ℕ) [Fact p.Prime] : (0 : Formalism.L2.G.W2 p n) = Zero.zero := rfl
set_option maxHeartbeats 1200000 in
theorem _root_.solution (sc : Scale) (Z Z' : Later B C) (L0 : LevelData (recOf Z)) (T : ∀ u, Forms0 (recOf Z) u) (g)
    (h : IsLocalFamily sc (recOf Z) L0 T g) : IsLocalFamily sc (recOf Z') L0 (fun u => forms0Re Z' (T u)) g := by
  delta IsLocalFamily GlobalTheory.Mem.ConcreteRecord.gatOf Formalism.L2.G.Cmp.StdB Formalism.L2.G.extRec Formalism.L2.Forms.sigD Formalism.L2.Forms.gramN Formalism.L2.Forms.badG at h ⊢
  dsimp +instances only [packC, locPackC, ORec, KfRec, embRec, Formalism.L2.G.nFr, LocPack.posOK, LocPack.gat, GlobalTheory.Mem.Top.ColOwe.forms0Re, GlobalTheory.Mem.Top.ColOwe.clsRe] at h ⊢
  dsimp +instances only [p2m_f1 Z Z', p2m_f2 Z Z', p2m_f3 Z Z', p2m_f7 Z Z', p2m_f8 Z Z', p2m_f9 Z Z', p2m_f10 Z Z', p2m_f11 Z Z', p2m_f12 Z Z', p2m_f13 Z Z', p2m_f14 Z Z', p2m_f15 Z Z', p2m_f16 Z Z', p2m_f17 Z Z', p2m_f18 Z Z', p2m_f19 Z Z', p2m_f20 Z Z', p2m_f21 Z Z', p2m_f22 Z Z', p2m_f23 Z Z', p2m_f26 Z Z', p2m_f27 Z Z', p2m_f28 Z Z', p2m_f29 Z Z', p2m_f30 Z Z', p2m_f31 Z Z', p2m_f32 Z Z', p2m_f33 Z Z', p2m_f34 Z Z', p2m_f35 Z Z', p2m_f36 Z Z', p2m_f37 Z Z', p2m_f38 Z Z', p2m_f39 Z Z', p2m_f40 Z Z', p2m_f41 Z Z', p2m_f42 Z Z', p2m_f43 Z Z', p2m_f44 Z Z', p2m_f45 Z Z', p2m_f46 Z Z', p2m_f47 Z Z', p2m_f48 Z Z', p2m_f49 Z Z', p2m_f50 Z Z', p2m_f56 Z Z', p2m_f57 Z Z', p2m_f58 Z Z', p2m_f59 Z Z', p2m_f68 Z Z', p2m_f69 Z Z', p2m_f70 Z Z', p2m_f71 Z Z', p2m_f72 Z Z', p2m_f73 Z Z', p2m_f74 Z Z', p2m_f75 Z Z', p2m_f76 Z Z', p2m_f77 Z Z', p2m_f78 Z Z', p2m_f79 Z Z', p2m_f80 Z Z', p2m_f81 Z Z', p2m_f82 Z Z', p2m_f114 Z Z', p2m_f141 Z Z', p2m_f142 Z Z', p2m_f143 Z Z', p2m_f144 Z Z', p2m_f145 Z Z', p2m_f146 Z Z', p2m_f147 Z Z', p2m_f148 Z Z', p2m_f149 Z Z', p2m_f150 Z Z', p2m_f151 Z Z', p2m_f152 Z Z', p2m_f153 Z Z', p2m_f154 Z Z', p2m_f155 Z Z', p2m_f182 Z Z', p2m_f198 Z Z', p2m_f199 Z Z', p2m_f200 Z Z', p2m_tau Z Z', p2m_hP Z Z', ↓p2m_p20 Z Z', ↓p2m_q1 Z Z', ↓p2m_q2 Z Z', ↓p2m_q3 Z Z', ↓p2m_q4 Z Z', ↓p2m_q5 Z Z', ↓p2m_q6 Z Z', ↓p2m_q7 Z Z', ↓p2m_q8 Z Z', ↓p2m_q9 Z Z', ↓p2m_q10 Z Z', ↓p2m_q11 Z Z', ↓p2m_q12 Z Z', ↓p2m_q13 Z Z', ↓p2m_q14 Z Z', ↓p2m_q15 Z Z', ↓p2m_q16 Z Z', ↓p2m_q17 Z Z', ↓p2m_q18 Z Z', ↓p2m_q19 Z Z', ↓p2m_q20 Z Z', ↓p2m_q21 Z Z', ↓p2m_q22 Z Z', ↓p2m_q23 Z Z', ↓p2m_q24 Z Z', ↓p2m_q25 Z Z', ↓p2m_q26 Z Z', ↓p2m_q27 Z Z', ↓p2m_q28 Z Z', ↓p2m_q29 Z Z', ↓p2m_q30 Z Z', ↓p2m_q31 Z Z', ↓p2m_q32 Z Z', ↓p2m_q33 Z Z', ↓p2m_q34 Z Z', ↓p2m_zero] at h ⊢
  exact h
end GlobalTheory.Mem.Top.Bl.TrueLocal
