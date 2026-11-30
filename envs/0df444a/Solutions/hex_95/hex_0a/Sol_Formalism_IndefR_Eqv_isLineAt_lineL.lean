-- Prove2me | solution 1 for Formalism.IndefR.Eqv.isLineAt_lineL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:02:39.699835+00:00
-- url     : https://prove2.me/submissions/74add14a-ac55-444b-bcaf-72ec278b12d9

import Definitions.hex_01.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AtTauExUniqueHolds
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Theorems.hex_93.hex_d7.Thm_Formalism_IndefR_Eqv_continuous_lineF
import Theorems.hex_e6.hex_5e.Thm_Formalism_IndefR_Eqv_compAt_thetaC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
open Classical
variable (D : D7)
variable (V : HSp D)
variable {m n : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (τ : D.what₂.Tau) (z : Matrix (Fin m) (Fin n) ℂ) :
    Datum.IsLineAt (thetaC D) τ z (lineL D τ z) :=
  ⟨continuous_lineF D τ z, fun t => fin_lineF D τ z t, fun t τ' => by
    rw [compAt_thetaC]; exact psi_lineF D τ τ' z t⟩
end Formalism.IndefR.Eqv
