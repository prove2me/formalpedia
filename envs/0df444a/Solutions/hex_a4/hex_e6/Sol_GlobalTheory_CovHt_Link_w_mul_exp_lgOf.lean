-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.w_mul_exp_lgOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T23:41:48.913119+00:00
-- url     : https://prove2.me/submissions/ebf84488-7bd0-4e22-aa2a-54433dc15683

import Mathlib
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DrViaNonneg
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_2b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNeg
import Definitions.hex_b8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormEqDrViaPower
import Theorems.hex_90.hex_21.Thm_GlobalTheory_CovHt_Link_lgOf_eq_stepSumVia
import Theorems.hex_0b.hex_fd.Thm_GlobalTheory_CovHt_Link_mul_exp_log_add
import Theorems.hex_10.hex_8d.Thm_GlobalTheory_CovHt_Link_residueCharacteristic_eq_of_mem
import Theorems.hex_ab.hex_a5.Thm_GlobalTheory_CovHt_Link_w_eq_norm_ioOf_rpow
import Theorems.hex_0d.hex_b1.Thm_GlobalTheory_CovHt_Link_w_valAt_mul_change
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_ce.hex_c8.Thm_GlobalTheory_MorAlg_IsPull_eqn
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_9c.hex_b2.Thm_GlobalTheory_TrueGeo_Base_isEqn_eqn
import Theorems.hex_91.hex_c9.Thm_GlobalTheory_TrueGeo_ProjTest_isEqn_eqn
import Theorems.hex_26.hex_83.Thm_GlobalTheory_TrueGeo_isEqn_eqn
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_41.hex_61.Thm_GradedLogInvariants_GlobalTheory_CompanionTheory_GradedInv_isEqn_prod
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open AlgebraicGeometry CategoryTheory
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
open Formalism.L2.Geo GlobalTheory.Toroidal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
namespace GlobalTheory.CovHt.Link
theorem _root_.solution (w : Sym E →₀ ℤ) (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (hv : (p : 𝓞 F) ∈ v.asIdeal) (ε : Ext v) (y : AlgPt Y.Y) {f : Y.Y.Fn} (hf : f ∈ Y.Y.H0 (divOf Y (expo Dw w))) :
    ε.w (valAt y.1 (f * (eqn (divOf Y (expo Dw w)) (below y.1) : Y.Y.Fn))) * Real.exp (lgOf Y w v ε y) =
      (‖ioOf p ε (valAt y.1 (f * ((∏ z : Letter Dw,
        ((Y.gr_spec (below y.1)).choose_spec.choose_spec.choose z.1 z.2) ^ expo Dw w z : Y.Y.Fnˣ) : Y.Y.Fn)))‖ *
        Real.exp (stepSumVia Y w p y.1 (ioOf p ε))) ^ (-Real.log (ε.w (p : AlgebraicClosure F)) / Real.log p) := by
  have hw := w_eq_norm_ioOf_rpow p v hv ε
  obtain rfl : resP v = p := residueCharacteristic_eq_of_mem p v hv
  obtain ⟨hb, hm⟩ := w_valAt_mul_change ε y
    (GradedLogInvariants.GlobalTheory.CompanionTheory.GradedInv.isEqn_prod Y (below y.1) (expo Dw w))
    (Base.isEqn_eqn (divOf Y (expo Dw w)) (below y.1)) hf
  rewrite [lgOf_eq_stepSumVia]
  exact mul_exp_log_add hb (norm_nonneg _) (hm.trans (hw _))
end GlobalTheory.CovHt.Link
