-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.CarPinTor.haarAtC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:14:18.181492+00:00
-- url     : https://prove2.me/submissions/b3fc9bf5-0430-4581-8502-2ad236613da0

import Mathlib
import Definitions.hex_aa.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotTrHolds
import Definitions.hex_f6.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinCut
import Definitions.hex_e7.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_HaarMeasureTransportInvariant
import Theorems.hex_99.hex_4e.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_haar_measure_transport_invariant
import Theorems.hex_05.hex_bc.Thm_Formalism_L2_SG_Pf_Carrier_CarPinTor_fin_g
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT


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
open scoped ENNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.CarPinTor
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.LocWSOf Formalism.MainNotions.S
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {θ : ℝ} (C : Choice X θ)
namespace Formalism.L2.SG.Pf.Carrier.CarPinTor
theorem _root_.solution (u u' : D.what₂.Word) (τ : D.what₂.Tau) : HaarAtC C u u' τ := by
  intro γ μRv ν hP
  obtain ⟨-, -, -, hH, hq⟩ := hP
  have hT := Formalism.L2.SG.Pf.BaseOf.transpC X C (vOf X τ)
  obtain ⟨hc, hl, hne⟩ := haar_measure_transport_invariant hT u u' γ μRv hH
  exact ⟨hc, hl, fun K hK => fin_g hT μRv ν hq K hK, hne⟩
end Formalism.L2.SG.Pf.Carrier.CarPinTor
