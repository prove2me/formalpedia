-- Prove2me | solution 2 for GlobalTheory.SlocTie.loc_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:45:24.20958+00:00
-- url     : https://prove2.me/submissions/b09dcfa5-8ddb-4e49-8fb6-02fffd4e1235

import Mathlib
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_53.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_VolPin
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
import Definitions.hex_9b.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinLoc
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_c8.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBruhatFunctionLocalBesselIntegralEqL2Mass
import Theorems.hex_d9.hex_53.Thm_Formalism_FourierDecayAlt_P_B2x9_nu_conc
import Theorems.hex_62.hex_8d.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_nu_conc
import Theorems.hex_ae.hex_93.Thm_Formalism_L2_SG_Pf_AmpWinLoc_bruhat_mulMap
import Theorems.hex_23.hex_7c.Thm_Formalism_L2_SG_Pf_AmpWinLoc_loc_id
import Theorems.hex_be.hex_fe.Thm_Formalism_L2_SG_Pf_Choice_Tr_pos
import Theorems.hex_08.hex_03.Thm_Formalism_L2_SG_Pf_GoodS_nu_conc
import Theorems.hex_a5.hex_1a.Thm_Formalism_L2_SG_Pf_GoodS_phi_eq
import Theorems.hex_01.hex_52.Thm_Formalism_L2_SG_Pf_LocF_muS_haar
import Theorems.hex_e3.hex_94.Thm_Formalism_L2_SG_Pf_haarTr
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_6c.hex_06.Thm_PI_UnitaryGroupMassFormula_LCG_phi_eq
import Theorems.hex_7c.hex_0d.Thm_WlocSk_nu_conc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.LocWSOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.AmpWinLoc
noncomputable section
open GlobalTheory GlobalTheory.SlocTie
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace GlobalTheory.SlocTie
theorem _root_.solution (D : D7) (X : HidaSetting D) (θ : ℝ) (C : Choice X θ) (hB : WuBessel C) (u : D.what₂.Word)
    (τ : D.what₂.Tau) :
    ∃ β : Formalism.REAL.UJ (X.B.I.ε (vOf X τ)) → ℝ≥0∞, Measurable β ∧
      (∀ x, ∫⁻ s, β (s * x) ∂(QPK.mulMap (muNl C τ (vOf X τ)) (muHl C u τ (vOf X τ))) = 1) ∧
      ∫⁻ y, β y * ‖X.Wloc u (vOf X τ) y‖ₑ ^ 2 ∂(Formalism.REAL.muG (X.B.I.ε (vOf X τ))) =
        l2SG (C.nuS u τ) (phiOf hB u τ) := by
  obtain ⟨β, hβm, hβ1⟩ := bruhat_mulMap C u τ
  refine ⟨β, hβm, hβ1, ?_⟩
  have hid := loc_id (shiftC C) u τ hβm hβ1
  rw [hid]
  obtain ⟨hz, hTz⟩ := Formalism.L2.SG.Pf.zTr C u τ
  have hT : 0 < Formalism.QuantumDeterminants.Tz D.R.k D.R.rS (zB X (C.Qi τ) u τ) := by rw [hTz]; exact Formalism.L2.SG.Pf.Choice.Tr_pos D u
  have hconc := Formalism.L2.SG.Pf.GoodS.nu_conc hz hT (Formalism.L2.SG.Pf.haarTr C τ) (Formalism.L2.SG.Pf.LocF.muS_haar C u τ)
    (C.nuS_q u τ)
  have hae : ∀ᵐ x ∂(C.nuS u τ), Matrix.of x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS) := by
    rw [ae_iff]; exact hconc
  show ∫⁻ x, (‖wT C u τ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂((C.nuS u τ).map (Ry C τ)) =
    ∫⁻ x, (‖phiOf hB u τ (Matrix.of x)‖₊ : ℝ≥0∞) ^ 2 ∂(C.nuS u τ)
  rw [MeasureTheory.lintegral_map_equiv]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with x hx
  rw [Formalism.L2.SG.Pf.GoodS.phi_eq C hB u τ _ hx]
  rfl
end GlobalTheory.SlocTie
