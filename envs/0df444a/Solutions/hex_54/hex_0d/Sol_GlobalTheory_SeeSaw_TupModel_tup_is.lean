-- Prove2me | solution 1 for GlobalTheory.SeeSaw.TupModel.tup_is
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T06:40:52.727961+00:00
-- url     : https://prove2.me/submissions/b1df50a6-b84a-4f0a-8f32-38a5b90b0570

import Mathlib
import Definitions.hex_37.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValLastX
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsClosedOfLocallyCompactSpace
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdelicUnitaryTopCong
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_StepVanOfStepX
import Theorems.hex_97.hex_20.Thm_GlobalTheory_SeeSaw_TupModel_vol_ext
import Theorems.hex_7b.hex_fc.Thm_P2M_GlobalTheory_SeeSaw_TupModel_vol___1728df965507
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_SeeSaw_TupModel_vol_F
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.TupModel
variable {D : D7} {u : D.what₂.Word}
variable (d : Dat D u) (hb : d.Base)
namespace GlobalTheory.SeeSaw.TupModel
theorem _root_.solution (hst : d.Stab) : (tup d hb).Is where
  sBF j ρ h := ⟨(hb.sBF j ρ h).1, vol_ext ((hb.sBF j ρ h).2.1.trans (vol_μ d hb (by omega)).symm)
    ((hb.sBF j ρ h).2.2.trans (vol_F d hb (by omega)).symm)⟩
  sFB j σ h := ⟨(hb.sFB j σ h).1, vol_ext ((hb.sFB j σ h).2.1.trans (vol_μ d hb (by omega)).symm)
    ((hb.sFB j σ h).2.2.trans (vol_F d hb (by omega)).symm)⟩
  pt j h := (hb.p j h).theta
  ptT j h := (hb.pT j h).theta
  CC j _ := ⟨_, _, le_rfl⟩
  CT := ⟨_, _, le_rfl⟩
  io j h G P v := by
    rw [one_smul]
    funext g
    have := (hb.p j h).io.eq G P v g
    rw [← vol_μ d hb h, ← vol_F d hb h] at this
    exact this
  ioT j h F P v := by
    rw [one_smul]
    funext g
    exact (hb.pT j h).io.eq F P v g
  cI _ _ := one_ne_zero
  ker j h _ _ := hb.k j h
  e j _ g hg := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hg)
    exact hb.t j
  eT _ _ _ g hg := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hg)
    exact one_mem _
  stabK := hst.1
  stabS := hst.2.1
end GlobalTheory.SeeSaw.TupModel
