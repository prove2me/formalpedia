-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyIntQ.BM.locDDQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:24:19.16907+00:00
-- url     : https://prove2.me/submissions/b1a9a010-91eb-4abb-b85f-ce635225ecfb

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Definitions.hex_10.hex_40.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_Inputs2Of
import Definitions.hex_13.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyIntQ
import Definitions.hex_0f.hex_c4.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocDDQ
import Theorems.hex_87.hex_06.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_bessel_nonvanishing_L2
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_c6.hex_80.Thm_CompanionTheory_Lime_BM_inputs
import Theorems.hex_9b.hex_01.Thm_CompanionTheory_Lime_BM_shape
import Theorems.hex_87.hex_44.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_DD_smooth
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_db.hex_42.Thm_Formalism_FourierDecayAlt_P_S3dx6_mem_DD
import Theorems.hex_a3.hex_c2.Thm_Formalism_FourierDecayAlt_P_schur_hermitian
import Theorems.hex_d3.hex_4f.Thm_Formalism_L2_SG_Pf_WuBL_sideQ
import Theorems.hex_10.hex_a6.Thm_Formalism_L2_SG_Pf_WuBL_wuBesselOfLoc
import Theorems.hex_ae.hex_be.Thm_Formalism_L2_SG_Pf_colsTypeTr
import Theorems.hex_6f.hex_b7.Thm_Formalism_L2_SG_Pf_dsTr
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_64.hex_8d.Thm_Formalism_L2_SG_RealObj_EnergyIntQ_mem_DD
import Theorems.hex_a1.hex_d9.Thm_Formalism_MainNotions_BridgeCS3dBOW_besselOfW_holds
import Theorems.hex_a1.hex_94.Thm_Formalism_MainNotions_BridgeCS3d_isBesselMapSm_iff
import Theorems.hex_b2.hex_e5.Thm_P2M_Formalism_L2_SG_RealObj_EnergyIntQ_psiGen_const__5506ba101f82


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.Choice
open Formalism.L2.SG.Pf.WuBL
open scoped InnerProductSpace ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyIntQ
open Formalism.L2.SG.RealObj.EnergyIntQ.BM
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.RealObj.EnergyIntQ.BM
theorem _root_.solution (hI : CompanionTheory.Lime.BM.Inputs2) (hRT : ReproTr) (hL2 : L2RightTranslation) (hGp : GapOfHyp)
    (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) (C : Choice X θ) (hLF : LocFactor C) (u : D.what₂.Word)
    (τ : D.what₂.Tau) :
    ∃ (l : X.B.H (vOf X τ) → X.Vloc u (vOf X τ)) (a : ℂ),
      (∀ x ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp (sigB X (C.Q τ) (C.Qi τ) τ) (v0Of C τ),
        ∀ y ∈ Formalism.FourierDecayAlt.ThreeDimData.DDsp (sigB X (C.Q τ) (C.Qi τ) τ) (v0Of C τ),
          Formalism.FourierDecayAlt.ThreeDimData.be (zB X (C.Qi τ) u τ) (cS D) (piB X (C.Q τ) (C.Qi τ) u τ) (sigB X (C.Q τ) (C.Qi τ) τ)
            (C.muW u τ) (muNB D θ) x y = (innerSL ℂ (l y)).smulRight (l x)) ∧
      ∀ γ, X.Wloc u (vOf X τ) γ = a • l (X.B.σ (vOf X τ) (uMat γ) (X.B.w (vOf X τ))) := by
  obtain ⟨h, hHC, hDS', hgap, hok, hz, hT, hc, hty, hlow, hμG, hμW, hμN, hq, hWc, hWe, hWr, hne, hfin⟩ :=
    sideQ hRT hL2 hGp hG hLF (fun u τ => Formalism.L2.SG.Pf.colsTypeTr C u τ) u τ
  have hSide : Formalism.FourierDecayAlt.ThreeDimData.Side D.R.k D.R.rS (epsSH D.R) (lamD D τ) h (sigB X (C.Q τ) (C.Qi τ) τ) (v0Of C τ)
      (zB X (C.Qi τ) u τ) (cS D) (fun i => ((D.hcW u τ).u i : ℝ)) (piB X (C.Q τ) (C.Qi τ) u τ) (C.muW u τ) (muNB D θ)
      (muGB X (C.Q τ) (C.Qi τ) τ) (C.nuS u τ) :=
    ⟨hHC, hDS', hgap, hok, hlow, hz, hT, hc, hty, hμW, hμN, hμG, hq⟩
  obtain ⟨x0, hx0, y0, hy0, hbe⟩ := CompanionTheory.D.Upq.BesselFunctionalConstruction.bessel_nonvanishing_L2 CompanionTheory.Lime.BM.inputs Formalism.FourierDecayAlt.P.schur_hermitian D.R.k D.R.rS
    (epsSH D.R) (lamD D τ) h _ _ (v0Of C τ) _ _ (cS D) _ _ _ _ _ _ hSide _ hWc hWe hWr (pos_iff_ne_zero.mpr hne) hfin
  obtain ⟨l, hl, ⟨x1, hx1, hlx1⟩, hbel⟩ := CompanionTheory.Lime.BM.shape hI.2.2.2 CompanionTheory.Lime.BM.inputs D.R.k D.R.rS (epsSH D.R) (lamD D τ) h _ _
    (v0Of C τ) _ _ (cS D) _ _ _ _ _ _ hSide ⟨x0, hx0, y0, hy0, hbe⟩
  have hWB : WuBessel C := wuBesselOfLoc hRT hL2 hGp C hG
    Formalism.MainNotions.BridgeCS3dBOW.besselOfW_holds hLF (fun τ => Formalism.L2.SG.Pf.dsTr C τ)
    (fun τ => Formalism.L2.SG.Pf.haarTr C τ) (fun u τ => Formalism.L2.SG.Pf.colsTypeTr C u τ)
  obtain ⟨B, hB, hWB'⟩ := hWB u τ
  have hDDs := Formalism.FourierDecayAlt.P.DDSmoothness.DD_smooth hI.2.2.1 hHC hDS' hlow
  have hB' : PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) (zB X (C.Qi τ) u τ)
      (PI.BesselMapUniq.psiGen D.R.k D.R.rS (zB X (C.Qi τ) u τ) (fun _ => cS D)) (sigB X (C.Q τ) (C.Qi τ) τ)
      (piB X (C.Q τ) (C.Qi τ) u τ) B := by
    rw [psiGen_const']; exact (Formalism.MainNotions.BridgeCS3d.isBesselMapSm_iff _ _ _ _ B).1 hB
  have hl' : PI.BesselMapUniq.IsBesselMapSm (k := D.R.k) (r := D.R.rS) (zB X (C.Qi τ) u τ)
      (PI.BesselMapUniq.psiGen D.R.k D.R.rS (zB X (C.Qi τ) u τ) (fun _ => cS D)) (sigB X (C.Q τ) (C.Qi τ) τ)
      (piB X (C.Q τ) (C.Qi τ) u τ) l := by
    rw [psiGen_const']; exact hl
  obtain ⟨a, b, hab, hlin⟩ := hI.2.2.2 D.R.k D.R.rS (epsSH D.R) (lamD D τ) h _ (sigB X (C.Q τ) (C.Qi τ) τ)
    (zB X (C.Qi τ) u τ) (fun _ => cS D) (fun i => ((D.hcW u τ).u i : ℝ)) _ (piB X (C.Q τ) (C.Qi τ) u τ)
    hok.1 hgap hok.2.1 hHC hDS' hz hT
    (fun _ => hc) hty B l hB' hl'
  have ha : a ≠ 0 := by
    intro ha0
    have hb : b ≠ 0 := hab.resolve_left (fun h => h ha0)
    apply hlx1
    have := hlin x1 (hDDs x1 hx1)
    rw [ha0, zero_smul, zero_add] at this
    exact (smul_eq_zero.mp this).resolve_left hb
  refine ⟨l, -(b / a), fun x hx y hy => hbel x (hDDs x hx) y hy, fun γ => ?_⟩
  rw [hWB' γ]
  have hsm := hDDs _ (mem_DD C τ γ)
  have h0 := hlin _ hsm
  have e : B (X.B.σ (vOf X τ) (uMat γ) (X.B.w (vOf X τ))) =
      a⁻¹ • (a • B (X.B.σ (vOf X τ) (uMat γ) (X.B.w (vOf X τ)))) := by
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
  rw [e, eq_neg_of_add_eq_zero_left h0, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
end Formalism.L2.SG.RealObj.EnergyIntQ.BM
