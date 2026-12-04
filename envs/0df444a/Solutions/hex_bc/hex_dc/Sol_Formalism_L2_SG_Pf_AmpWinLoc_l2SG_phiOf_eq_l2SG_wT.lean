-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AmpWinLoc.l2SG_phiOf_eq_l2SG_wT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:11:25.874482+00:00
-- url     : https://prove2.me/submissions/dcd602c2-623b-46c5-8023-1e08ddf87a2f

import Mathlib
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Theorems.hex_d9.hex_53.Thm_Formalism_FourierDecayAlt_P_B2x9_nu_conc
import Theorems.hex_e9.hex_cf.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_norm_psi
import Theorems.hex_62.hex_8d.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_nu_conc
import Theorems.hex_1f.hex_a1.Thm_Formalism_FourierDecayAlt_P_S3dx6_norm_psi
import Theorems.hex_e2.hex_e3.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_norm_psi
import Theorems.hex_5e.hex_50.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_norm_psi
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_08.hex_03.Thm_Formalism_L2_SG_Pf_GoodS_nu_conc
import Theorems.hex_a5.hex_1a.Thm_Formalism_L2_SG_Pf_GoodS_phi_eq
import Theorems.hex_6f.hex_e6.Thm_Formalism_L2_SG_Pf_WuBL_l2RightTranslation_thm
import Theorems.hex_e3.hex_8a.Thm_Formalism_L2_SG_Pf_WuBL_norm_psi
import Theorems.hex_69.hex_fb.Thm_Formalism_L2_SG_Pf_WuBL_wT_off
import Theorems.hex_ae.hex_be.Thm_Formalism_L2_SG_Pf_colsTypeTr
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_b4.hex_05.Thm_P2M_Formalism_MainNotions_BridgeLemma__lbRepOfHC_proved_359b32b90b62
import Theorems.hex_6c.hex_06.Thm_PI_UnitaryGroupMassFormula_LCG_phi_eq
import Theorems.hex_93.hex_6a.Thm_PI_WBL_Cv_norm_psi
import Theorems.hex_7c.hex_0d.Thm_WlocSk_nu_conc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.QuantumDeterminants
  Formalism.L2.SG.Pf.Choice
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AmpWinLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ) (u : D.what₂.Word) (τ : D.what₂.Tau)
namespace Formalism.L2.SG.Pf.AmpWinLoc
theorem _root_.solution (hLF : LocFactor C) (hB : WuBessel C) :
    l2SG (C.nuS u τ) (phiOf hB u τ) = l2SG (C.nuS u τ) (wT C u τ) := by
  obtain ⟨hwsm, hw1, hSH, hWc, hWe, hWr, hne, hfin⟩ := hLF u τ
  obtain ⟨hz, hTz⟩ := Formalism.L2.SG.Pf.zTr C u τ
  have hT : 0 < Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by rw [hTz]; exact Tr_pos D u
  have hHG := Formalism.L2.SG.Pf.haarTr C τ
  have hq := C.nuS_q u τ
  have hy := C.y_mem τ
  have hconc := Formalism.L2.SG.Pf.GoodS.nu_conc hz hT hHG hSH hq
  have hπ := Formalism.MainNotions.BridgeLemma₃.lbRepOfHC_proved D.R.k D.R.rS _ _ _ _ hz hT (Formalism.L2.SG.Pf.colsTypeTr C u τ)
  have hinv : ∀ s ∈ Sset D.R.k D.R.rS (zB X (C.Qi τ) u τ), ∀ x ∈ UH (Hpk D.R.k D.R.rS),
      ‖wT C u τ (s * x)‖ = ‖wT C u τ x‖ := by
    rintro _ ⟨h0, hh0, n0, hn0, rfl⟩ x hx
    rw [hWe h0 hh0 n0 hn0 x hx, norm_smul, psiS, Formalism.L2.SG.Pf.WuBL.norm_psi, one_mul, hπ.2.1 h0 hh0]
  have heq := Formalism.L2.SG.Pf.WuBL.l2RightTranslation_thm D.R.k D.R.rS _ hz hT _ _ _ hHG hSH hq _ (wT C u τ) hWc
    (Formalism.L2.SG.Pf.WuBL.wT_off C u τ) hinv (C.y τ) hy
  have hae : ∀ᵐ x ∂(C.nuS u τ), Matrix.of x ∈ UH (Hpk D.R.k D.R.rS) := by
    rw [ae_iff]; exact hconc
  have hphi : l2SG (C.nuS u τ) (phiOf hB u τ) = l2SG (C.nuS u τ) (fun x => wT C u τ (x * C.y τ)) := by
    unfold l2SG
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [Formalism.L2.SG.Pf.GoodS.phi_eq C hB u τ _ hx]
  rw [hphi, heq]
end Formalism.L2.SG.Pf.AmpWinLoc
