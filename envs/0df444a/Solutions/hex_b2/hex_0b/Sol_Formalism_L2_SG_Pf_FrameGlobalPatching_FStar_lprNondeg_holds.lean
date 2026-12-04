-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.lprNondeg_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:26:07.405482+00:00
-- url     : https://prove2.me/submissions/93d6c422-8d28-486a-8725-6344edd88597

import Mathlib
import Definitions.hex_01.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfC
import Definitions.hex_b1.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarCohPfH
import Definitions.hex_5e.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarGenLoc
import Definitions.hex_09.hex_92.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfD
import Theorems.hex_34.hex_f0.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LprND_gram_pair_ne
import Theorems.hex_49.hex_43.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LprND_span_frameAct
import Theorems.hex_7b.hex_81.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_LprND_gramInvE_loc
import Theorems.hex_65.hex_ad.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_genLoc_rows
import Theorems.hex_1a.hex_f4.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_gval_repF
import Theorems.hex_81.hex_e2.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_iso_locF__e1ae93102a95
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_1a.hex_b9.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_local_discriminant_unit_of_det
import Theorems.hex_fc.hex_2b.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_starMinors_holds
import Theorems.hex_21.hex_5f.Thm_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_d3.hex_7f.Thm_Formalism_MainNotions_S_Loc_HermSp_LprU_dl_full
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_28.hex_8a.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF__4e26e0138dd4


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
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc.HermSp.LprU
open LprND
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution : LprNondeg Zd u u' F0 what₂ := by
  intro hrows γ Z hC F' hP p
  obtain ⟨w, hγ, -, -, -, -⟩ := id hC
  have hΛ : Submodule.IsLattice D.host.E γ.lam := (hrows.1 γ.lam γ.mem).1.1
  have hgen := genLoc_rows Zd hrows γ w hγ p
  have hZ : ZhatL (lf D F0) F' = Z := hP.1.2.2.2.2
  have hdet : Z.det ≠ 0 := (starMinors_holds u u' F0 what₂ γ Z hC).1
  have hsK : ∀ k, IsUnit (Sum.elim (fun a => sgnP D p a * frFac Zd.δ p a)
      (fun b => sgnP' D p b * frFac Zd.δ p b) k) := by
    intro k
    cases k with
    | inl a => exact Formalism.L2.SG.Pf.ScalarFramePf.isUnit_sF Zd p a
    | inr b => exact Formalism.L2.SG.Pf.ScalarFramePf.isUnit_sF' Zd p b

  have n1 : GramInvE (locH Zd p) (Sum.elim (tLoc Zd p γ).f (tLoc Zd p γ).f') := by
    have e : Sum.elim (tLoc Zd p γ).f (tLoc Zd p γ).f' = fun k => Sum.elim (fun a => sgnP D p a * frFac Zd.δ p a)
        (fun b => sgnP' D p b * frFac Zd.δ p b) k • baseChange₂ D p (Sum.elim (frame (lf D F0)) (starFrame γ) k) := by
      funext k; cases k <;> rfl
    rw [e]
    refine gramInvE_loc Zd p _ _ hsK (gram_pair_ne γ.lam hΛ (lf D F0) (repF γ) rfl (gval_repF γ w hγ) _ ?_)
    have hu := admissibility_witness_unitriangular γ.lam (lf D F0) (repF γ)
    exact span_frameAct _ _ _ hu.1 hu.2
  have n2 : GramInvE (locH Zd p) (Sum.elim (tLoc Zd p γ).f (locF' Zd p F')) := by
    have e : Sum.elim (tLoc Zd p γ).f (locF' Zd p F') = fun k => Sum.elim (fun a => sgnP D p a * frFac Zd.δ p a)
        (fun b => sgnP' D p b * frFac Zd.δ p b) k • baseChange₂ D p (Sum.elim (frame (lf D F0)) (frame F') k) := by
      funext k; cases k <;> rfl
    rw [e]
    exact gramInvE_loc Zd p _ _ hsK (gram_pair_ne γ.lam hΛ (lf D F0) F' rfl hP.1.1.2.2 _ rfl)
  refine ⟨n1, n2, ?_, ?_, hgen.1.2.2.1.2.1, iso_locF' Zd p F'⟩
  · rw [← dl_full]; exact hgen.1.2.2.2.1
  · rw [← dl_full]; exact local_discriminant_unit_of_det Zd p γ Z F' hZ hdet
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
