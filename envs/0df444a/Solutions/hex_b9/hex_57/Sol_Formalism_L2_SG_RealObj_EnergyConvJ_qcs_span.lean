-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.EnergyConvJ.qcs_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:35:04.530496+00:00
-- url     : https://prove2.me/submissions/95bf1ba6-c567-4dd0-a1b9-9c049798674d

import Mathlib
import Definitions.hex_45.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MeasurableSetNotUH
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Definitions.hex_0c.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SsetOfSloc
import Theorems.hex_c6.hex_c4.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_sum_low
import Theorems.hex_e8.hex_79.Thm_Formalism_L2_SG_RealObj_EnergyConvJ_qcs_e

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
open Formalism.L2.SG.RealObj.EnergyIntTor Formalism.L2.SG.RealObj.EnergyIntLoc Formalism.QuantumDeterminants
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.EnergyConvJ
variable {D : D7} {X : HidaSetting D} {θ : ℝ}
namespace Formalism.L2.SG.RealObj.EnergyConvJ
theorem _root_.solution (C : Choice X θ) (τ : D.what₂.Tau) (a : ℕ) (ha : a ≤ D.R.rS)
    (w : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (hw : ∀ i : Fin (2 * D.R.rS + D.R.k + 1), a ≤ i.val → w i = 0) :
    Qcs C τ *ᵥ w ∈ spanLt (fun b => rv X.B.I (vOf X τ) (X.eR b)) a := by
  rw [sum_low (Qcs C τ) a ha w hw]
  refine Submodule.sum_mem _ fun b _ => ?_
  split_ifs with hb
  · rw [qcs_e C τ b]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    delta spanLt
    exact Submodule.subset_span ⟨b, hb, rfl⟩
  · rw [zero_smul]
    exact Submodule.zero_mem _
end Formalism.L2.SG.RealObj.EnergyConvJ
