-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.bwd_typed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:50:00.764556+00:00
-- url     : https://prove2.me/submissions/6deef236-3cbb-49e8-a63a-688e53159f23

import Mathlib
import Definitions.hex_19.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaB
import Definitions.hex_c0.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIota
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_32.hex_31.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_baseChange_mem_perp_sup
import Theorems.hex_f5.hex_50.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BwdNP_bcP_X
import Theorems.hex_67.hex_0f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_g1
import Theorems.hex_fd.hex_63.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_g2
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_5f.hex_a9.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_baseChangeAt_perp__b7c71ca0d124
import Theorems.hex_a8.hex_eb.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_X__ac14712aa5e9
import Theorems.hex_1d.hex_30.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_bcP_perp_f__a12f9b66b97d
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq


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
open BwdCut BwdBetaCut BwdNP BetaI IotaBP
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
set_option maxHeartbeats 1000000
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
theorem _root_.solution (p : PlF D) (g : Loc.SplitG (Zd.M p).L) (hsp : (Zd.M p).split = some g)
    (γ : TermDef.Term D u u' F0 what₂) (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (Λ₂ : Submodule (𝓞 D.host.E) (VS D).V)
    (φ' : (locH Zd p).Wb (tLoc Zd p γ).f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (locF' Zd p F'₂))
    (hR : Prod.map φ' (LinearEquiv.refl (D.s.atP p).Ep ((locH Zd p).Wb (tLoc Zd p γ).f)) ''
      (locH Zd p).iotaGraph g (tLoc Zd p γ) = (locH Zd p).iotaGraph g (t2 Zd p γ F'₂ Λ₂))
    (β₀ β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hPin : ∀ (m : (VS D).V) (hm : baseChange₂ D p m ∈ (locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f'))
      (hm₂ : baseChange₂ D p (β₀ m) ∈ (locH Zd p).perp ((locH Zd p).X (locF' Zd p F'₂))),
      m ∈ orth (VS D) (Xsp (repF γ)) →
      φ' ((locH Zd p).mkW (tLoc Zd p γ).f' ⟨baseChange₂ D p m, hm⟩) = (locH Zd p).mkW (locF' Zd p F'₂) ⟨baseChange₂ D p (β₀ m), hm₂⟩)
    (hβ₀o : ∀ m ∈ orth (VS D) (Xsp (repF γ)), β₀ m ∈ orth (VS D) (Xsp (liftF F'₂)))
    (hβo : ∀ m ∈ orth (VS D) (Xsp (repF γ)), β m ∈ orth (VS D) (Xsp (liftF F'₂)))
    (hβd : ∀ m ∈ orth (VS D) (Xsp (repF γ)), β₀ m - β m ∈ Xsp (liftF F'₂)) (hβΛ : ∀ y ∈ γ.lam, β y ∈ Λ₂)
    (hu : ∀ a, IsUnit (TermLoc.sgnP D p a * frFac Zd.δ p a))
    (hXo : Xsp (lf D F0) ≤ orth (VS D) (Xsp (lf D F0)))
    (hXo₂ : Xsp (liftF F'₂) ≤ orth (VS D) (Xsp (liftF F'₂)))
    (hA1 : ∀ w ∈ lattice₂ D Zd.M p γ.lam, w ∈ (locH Zd p).X (tLoc Zd p γ).f → w ∈ lattice₂ D Zd.M p (XLam γ.lam (lf D F0)))
    (hB1 : ∀ w ∈ lattice₂ D Zd.M p γ.lam, w ∈ (locH Zd p).X (tLoc Zd p γ).f' →
      w ∈ lattice₂ D Zd.M p (XLam γ.lam (repF γ)))
    {x' l l₂ μ ξ ξ' : (VS D).V} (hx'Λ : x' ∈ γ.lam) (hx'o : x' ∈ orth (VS D) (Xsp (repF γ))) (hlΛ : l ∈ γ.lam)
    (hlo : l ∈ orth (VS D) (Xsp (lf D F0))) (hl₂Λ : l₂ ∈ Λ₂) (hl₂o : l₂ ∈ orth (VS D) (Xsp (lf D F0)))
    (hll₂ : l - l₂ ∈ Xsp (lf D F0)) (hμ : μ ∈ Λ₂) (hξ : ξ ∈ XLam Λ₂ (lf D F0)) (hξ' : ξ' ∈ XLam Λ₂ (liftF F'₂))
    (heq : l₂ - β x' = ((gS D : ℕ) : D.host.E) • μ + ξ + ξ') :
    baseChange₂ D p (l - x') ∈ lattice₂ D Zd.M p (NgX γ.lam (gS D) (lf D F0) (repF γ)) := by
  have hξX : ξ ∈ Xsp (lf D F0) := (Submodule.mem_inf.1 hξ).2
  have hξ'X : ξ' ∈ Xsp (liftF F'₂) := (Submodule.mem_inf.1 hξ').2
  have hp1 := BwdNP.baseChange_mem_perp_sup Zd p γ (sub_mem hl₂o (hXo hξX))
  have hp2 := BetaI.baseChangeAt_perp' Zd p F'₂ (add_mem (hβo _ hx'o) (hXo₂ hξ'X))
  have hG1 := g1 Zd p (lf D F0) (liftF F'₂) (t2 Zd p γ F'₂ Λ₂) rfl g hsp hl₂Λ (hβΛ _ hx'Λ) hμ hξ hξ' heq hp1 hp2
  rw [← hR] at hG1
  obtain ⟨⟨a', a⟩, ha, hpair⟩ := hG1
  obtain ⟨ha', haa⟩ := Prod.mk.inj hpair
  have hp₁' := BetaI.bcP_perp_f' Zd p γ hx'o
  have hm₂ := BetaI.baseChangeAt_perp' Zd p F'₂ (hβ₀o _ hx'o)
  have hpl := BwdNP.baseChange_mem_perp_sup Zd p γ hlo
  have ea' : a' = (locH Zd p).mkW (tLoc Zd p γ).f' ⟨baseChange₂ D p x', hp₁'⟩ := by
    apply φ'.injective
    rw [ha', hPin x' hp₁' hm₂ hx'o]
    refine (Submodule.Quotient.eq _).2 ?_
    show baseChange₂ D p (β x' + ξ') - baseChange₂ D p (β₀ x') ∈ (locH Zd p).X (locF' Zd p F'₂)
    rw [← map_sub]
    refine BetaI.bcP_X' Zd p F'₂ ?_
    have e : β x' + ξ' - β₀ x' = ξ' - (β₀ x' - β x') := by abel
    rw [e]; exact sub_mem hξ'X (hβd _ hx'o)
  have ea : a = (locH Zd p).mkW (tLoc Zd p γ).f ⟨baseChange₂ D p l, hpl⟩ := by
    refine (show a = (locH Zd p).mkW (tLoc Zd p γ).f ⟨baseChange₂ D p (l₂ - ξ), hp1⟩ from haa).trans ?_
    refine (Submodule.Quotient.eq _).2 ?_
    show baseChange₂ D p (l₂ - ξ) - baseChange₂ D p l ∈ (locH Zd p).X (tLoc Zd p γ).f
    rw [← map_sub]
    refine BwdNP.bcP_X Zd p γ hu ?_
    have e : l₂ - ξ - l = -((l - l₂) + ξ) := by abel
    rw [e]; exact neg_mem (add_mem hll₂ hξX)
  rw [ea', ea] at ha
  exact g2 Zd p (lf D F0) (repF γ) (tLoc Zd p γ) rfl g hsp hlΛ hx'Λ hpl hp₁' ha hA1 hB1
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
