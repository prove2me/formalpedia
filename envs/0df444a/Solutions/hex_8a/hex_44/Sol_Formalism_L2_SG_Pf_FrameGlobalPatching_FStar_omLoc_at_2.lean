-- Prove2me | solution 2 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.omLoc_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T20:45:55.5148+00:00
-- url     : https://prove2.me/submissions/d407af5d-1efb-40d9-ac92-67884559e4cd

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Theorems.hex_a5.hex_cb.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_dl_last
import Theorems.hex_2c.hex_d7.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_sendsTo_refl_mem
import Theorems.hex_9f.hex_1f.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_smul_combine
import Theorems.hex_ff.hex_24.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_omL_eq
import Theorems.hex_5a.hex_23.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_OmL_descend
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_52.hex_6d.Thm_PI_GGConvScalarW_IsUTm_mul
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_49.hex_36.Thm_PI_TCS_UT_mul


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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open OmL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution (p : PlF D) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Gγ G₂ : Fin (D.R.rS + 1) → (VS D).V)
    {Ωγ Ω₂ : (VS D).V} (hsγ : Ωγ ∈ Submodule.span D.host.E (Set.range Gγ))
    (hs₂ : Ω₂ ∈ Submodule.span D.host.E (Set.range G₂))
    (hγ : ∀ a, (VS D).hT (F0.fvec a) Ωγ = if a = Fin.last D.R.rS then 1 else 0)
    (h₂ : ∀ a, (VS D).hT (F0.fvec a) Ω₂ = if a = Fin.last D.R.rS then 1 else 0)
    (hunγ : IsUnit ((locH Zd p).Zhat (fL Zd p F0) (gL Zd p Gγ)).det)
    (hun2 : IsUnit ((locH Zd p).Zhat (fL Zd p F0) (gL Zd p G₂)).det)
    (hs : (locH Zd p).SendsTo (LinearEquiv.refl _ _ : (locH Zd p).Wb (fL Zd p F0) ≃ₗ[(D.s.atP p).Ep]
        (locH Zd p).Wb (fL Zd p F0)).toLinearMap
      ((locH Zd p).Dl (fL Zd p F0) (gL Zd p G₂) (D.R.rS + 1)) ((locH Zd p).Dl (fL Zd p F0) (gL Zd p Gγ) (D.R.rS + 1))
      ((locH Zd p).om' (fL Zd p F0) (gL Zd p Gγ)) ((locH Zd p).om' (fL Zd p F0) (gL Zd p G₂))) :
    Ω₂ - Ωγ ∈ F0.X := by
  have e1 := omL_eq Zd p F0 Gγ hsγ hγ hunγ
  have e2 := omL_eq Zd p F0 G₂ hs₂ h₂ hun2
  have hm := sendsTo_refl_mem (locH Zd p) (fL Zd p F0) (gL Zd p Gγ) (gL Zd p G₂) _ _ hs
  rw [dl_last, dl_last] at hm
  have hm2 := Submodule.smul_mem _ ((Zd.M p).L.cj (Formalism.L2.SG.Pf.ScalarFramePf.sF Zd p (Fin.last D.R.rS))) hm
  rw [smul_combine _ _ _ _ _ _ _ e1 e2, ← map_sub] at hm2
  obtain ⟨uu, huu⟩ := hun2.mul hunγ
  have hX := Submodule.smul_mem _ (↑uu⁻¹ : (D.s.atP p).Ep) hm2
  rw [← huu, smul_smul, Units.inv_mul, one_smul] at hX
  have hd := OmL.descend p F0 (fun i => Formalism.L2.SG.Pf.ScalarFramePf.sF Zd p i.castSucc) hX
  rw [← neg_sub]
  exact Submodule.neg_mem _ hd
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
