-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Bridge.hJ_fd_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:12:01.345568+00:00
-- url     : https://prove2.me/submissions/35d8ca04-79ab-4809-90c5-877899c98b41

import Mathlib
import Definitions.hex_94.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeNC
import Definitions.hex_8e.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BridgeRel
import Theorems.hex_79.hex_bb.Thm_P2M_Formalism_L2_SG_Pf_Bridge_herm_smul_right__401be0776993
import Theorems.hex_8d.hex_18.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_bvec
import Theorems.hex_dc.hex_02.Thm_Formalism_L2_SG_Pf_Bridge_Qi_f
import Theorems.hex_07.hex_99.Thm_Formalism_L2_SG_Pf_Bridge_herm_Q
import Theorems.hex_ac.hex_a0.Thm_Formalism_L2_SG_Pf_CarrierBase_herm_bvec
import Theorems.hex_da.hex_99.Thm_Formalism_L2_SG_Pf_CarrierBase_hpk_mulVec_esI
import Theorems.hex_be.hex_87.Thm_Formalism_QuantumDeterminants_GBasic_herm_bvec
import Theorems.hex_5b.hex_91.Thm_P2M_Formalism_FourierDecayAlt_P_Qx8_herm_smul_right__34189a3fdce0
import Theorems.hex_38.hex_7f.Thm_PI_StabPairsW_herm_bvec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Bridge
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {n : ℕ} {ε : Fin n → Bool} {r k : ℕ} {F : PtRepPf.Fr ε r k}
  {Qm : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ} {Qim : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ} {c : Fin r → ℂ}
namespace Formalism.L2.SG.Pf.Bridge
theorem _root_.solution (hT : TrHyp F Qm Qim c) (a : Fin r) (v : Fin (2 * r + k + 1) → ℂ) :
    hJ ε (F.fd a) (Qm *ᵥ v) = c a * v (Formalism.QuantumDeterminants.eI k r a) := by
  have e1 : F.fd a = Qm *ᵥ (Qim *ᵥ F.fd a) := by rw [Matrix.mulVec_mulVec, hT.h2, Matrix.one_mulVec]
  rw [e1, ← herm_Q hT, Qi_f hT, herm_smul_right', star_star, Formalism.L2.SG.Pf.CarrierBase.herm_bvec,
    Formalism.L2.SG.Pf.CarrierBase.hpk_mulVec_esI]
end Formalism.L2.SG.Pf.Bridge
