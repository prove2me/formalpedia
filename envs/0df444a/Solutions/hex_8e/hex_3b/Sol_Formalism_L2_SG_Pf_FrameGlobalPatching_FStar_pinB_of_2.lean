-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.pinB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:38:09.359864+00:00
-- url     : https://prove2.me/submissions/0a4d37e4-113e-4ca2-9372-084970f148ea

import Mathlib
import Definitions.hex_53.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SendsB
import Definitions.hex_36.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartialIsometryExtension
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Definitions.hex_34.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetZhatSwapUnit
import Definitions.hex_55.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIE
import Theorems.hex_3e.hex_1a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_sendsB_add
import Theorems.hex_1d.hex_32.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_sendsB_smul
import Theorems.hex_a8.hex_e0.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_sendsB_X
import Theorems.hex_68.hex_eb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_X_f__f2ab20c22d14
import Theorems.hex_bc.hex_53.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_z_orthG
import Theorems.hex_82.hex_80.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_X_le_orthG
import Theorems.hex_d3.hex_df.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_sends_beta_z
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_ce.hex_70.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_Gom_orth
import Theorems.hex_7c.hex_5a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_Xsp_of_frame
import Theorems.hex_e0.hex_6e.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_leadMinorE_full
import Theorems.hex_fc.hex_2b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starMinors_holds
import Theorems.hex_a4.hex_d5.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_star_frame_lead_minor
import Theorems.hex_3a.hex_e4.Thm_Formalism_L2_SG_Pf_LocalDenominators_hO
import Theorems.hex_82.hex_72.Thm_Formalism_L2_SG_Pf_orth_map_sat
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_5f.hex_a9.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_baseChangeAt_perp__b7c71ca0d124
import Theorems.hex_a8.hex_eb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_X__ac14712aa5e9
import Theorems.hex_1d.hex_30.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_perp_f__a12f9b66b97d
import Theorems.hex_a3.hex_4d.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdBetaCut_fvec_last__ee68012b45fb
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp
import Theorems.hex_fa.hex_bf.Thm_PI_TCS_mem_orth
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdCut BwdBetaCut BwdNP BetaI
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (hSp : SpanOm D) (hOm : PinOm Zd u u' F0 what₂) (hW0 : PartialIsometryExtension Zd u u' F0 what₂) :
    PinB Zd u u' F0 what₂ := by
  intro γ Z F'₂ φ φ' Λ₂ hB β₀ hiso hfr hW hO p m hm hm₂ hmo
  have hB0 := hB
  obtain ⟨-, hZ, hSt, -, -, -, -, hG⟩ := hB
  obtain ⟨-, hZ₁d, -⟩ := starMinors_holds u u' F0 what₂ γ Z hZ
  have hl1 := star_frame_lead_minor γ (D.R.rS + 1)
  rw [FsLA.leadMinorE_full, FsLA.leadMinorE_full] at hl1
  have hdet1 : (Zhat F0 (repF γ).fl).det ≠ 0 := fun h0 => hZ₁d (hl1.trans h0)
  have hzβ : β₀ (repF γ).fl.z = F'₂.fl.z := by
    have := hfr (Fin.last _)
    rwa [BwdBetaCut.fvec_last', BwdBetaCut.fvec_last'] at this
  have hXmap := BwdBetaCut.Xsp_of_frame β₀ _ _ hfr
  have horth : ∀ y ∈ orth (VS D) (Xsp (repF γ)), β₀ y ∈ orth (VS D) (Xsp (liftF F'₂)) := by
    intro y hy
    rw [← hXmap, Formalism.L2.SG.Pf.orth_map_sat β₀ hiso]
    exact Submodule.mem_map_of_mem hy
  have hmapX : ∀ x ∈ Xsp (repF γ), β₀ x ∈ Xsp (liftF F'₂) := fun x hx => by
    rw [← hXmap]; exact Submodule.mem_map_of_mem hx
  have k1 : ∀ y, y ∈ orth (VS D) (Xsp (repF γ)) →
      baseChange₂ D p y ∈ (locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f') := fun y hy => bcP_perp_f' Zd p γ hy
  have k2 : ∀ y, y ∈ orth (VS D) (Xsp (repF γ)) →
      baseChange₂ D p (β₀ y) ∈ (locH Zd p).perp ((locH Zd p).X (locF' Zd p F'₂)) :=
    fun y hy => baseChangeAt_perp' Zd p F'₂ (horth y hy)
  have hsp := hSp F0 (repF γ).fl hdet1 hG m hmo
  refine Exists.elim hsp fun x' h1 => ?_
  refine Exists.elim h1.2 fun w h2 => ?_
  refine Exists.elim h2.2 fun a h3 => ?_
  refine Exists.elim h3 fun b hmeq => ?_
  have hx' : x' ∈ (repF γ).fl.X := h1.1
  have hw : w ∈ orth (VS D) (F0.Xplus ⊔ (repF γ).fl.Xplus) := h2.1
  subst hmeq
  have ox : x' ∈ orth (VS D) (Xsp (repF γ)) := X_le_orthG (repF γ) hx'
  have hXle : (repF γ).fl.X ≤ F0.Xplus ⊔ (repF γ).fl.Xplus :=
    (show (repF γ).fl.X ≤ (repF γ).fl.Xplus from le_sup_left).trans le_sup_right
  have ow : w ∈ orth (VS D) (Xsp (repF γ)) := (PI.UnitaryGroupMassFormula.BetaLUniq.mem_orth (VS D)).2 fun x hx =>
    (PI.UnitaryGroupMassFormula.BetaLUniq.mem_orth (VS D)).1 hw x (hXle hx)
  have oz : (repF γ).fl.z ∈ orth (VS D) (Xsp (repF γ)) := z_orthG (repF γ)
  have oo : Gom F0.fvec (repF γ).fl.fvec ∈ orth (VS D) (Xsp (repF γ)) := BwdBetaCut.Gom_orth (lf D F0) (repF γ)
  have sx : SendsB Zd p γ F'₂ (φ' p) β₀ x' :=
    sendsB_X Zd p γ F'₂ (φ' p) β₀ (bcP_X_f' Zd p γ hx') (bcP_X' Zd p F'₂ (hmapX x' hx'))
  have sw : SendsB Zd p γ F'₂ (φ' p) β₀ w := hW0 γ Z F'₂ φ φ' Λ₂ hB0 β₀ hiso hfr hW hO p w hw
  have sz : SendsB Zd p γ F'₂ (φ' p) β₀ (repF γ).fl.z :=
    sends_beta_z Zd p γ F'₂ (φ' p) β₀ (hSt.2.1 p).2.2.2.2.2 hzβ
  have so : SendsB Zd p γ F'₂ (φ' p) β₀ (Gom F0.fvec (repF γ).fl.fvec) := hOm γ Z F'₂ φ φ' Λ₂ hB0 β₀ hiso hfr hW hO p
  have oxw := add_mem ox ow
  have oaz := Submodule.smul_mem _ a oz
  have obo := Submodule.smul_mem _ b oo
  have s1 := sendsB_add Zd p γ F'₂ (φ' p) β₀ (k1 _ ox) (k1 _ ow) (k2 _ ox) (k2 _ ow) sx sw
  have s2 := sendsB_add Zd p γ F'₂ (φ' p) β₀ (k1 _ oxw) (k1 _ oaz) (k2 _ oxw) (k2 _ oaz) s1
    (sendsB_smul Zd p γ F'₂ (φ' p) β₀ a (k1 _ oz) (k2 _ oz) sz)
  have s3 := sendsB_add Zd p γ F'₂ (φ' p) β₀ (k1 _ (add_mem oxw oaz)) (k1 _ obo) (k2 _ (add_mem oxw oaz))
    (k2 _ obo) s2 (sendsB_smul Zd p γ F'₂ (φ' p) β₀ b (k1 _ oo) (k2 _ oo) so)
  exact s3 hm hm₂
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
