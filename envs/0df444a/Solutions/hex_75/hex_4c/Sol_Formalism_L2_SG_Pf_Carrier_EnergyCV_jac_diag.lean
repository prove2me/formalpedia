-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.EnergyCV.jac_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:27:04.467789+00:00
-- url     : https://prove2.me/submissions/5056e587-dcf3-437e-8eac-231ceb894464

import Mathlib
import Definitions.hex_6a.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyPlace
import Definitions.hex_3a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierEnergyCV
import Theorems.hex_e5.hex_94.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_prod_Icc_range
import Theorems.hex_23.hex_1b.Thm_Formalism_L2_SG_Pf_Carrier_EnergyCV_norm_dl_diag
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open scoped ENNReal NNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyCV
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyCut Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.EnergyPf
  Formalism.L2.SG.Pf.Carrier.EnergyPlace
variable {r : ℕ}
namespace Formalism.L2.SG.Pf.Carrier.EnergyCV
theorem _root_.solution (c : Fin (r + 1) → ℂ) :
    JacV (Matrix.diagonal c) = ∏ i ∈ Finset.range r, (xN c i ^ 4) ^ (r - i) := by
  unfold JacV modC
  rw [← prod_Icc_range (fun i => xN c i ^ 4) r]
  refine Finset.prod_congr rfl fun l hl => ?_
  rw [Finset.mem_Icc] at hl
  rw [norm_dl_diag c l (by omega), Finset.prod_pow]
  ring
end Formalism.L2.SG.Pf.Carrier.EnergyCV
