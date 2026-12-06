-- Prove2me | solution 2 for Formalism.L2.SG.Pf.AllRowsPCount.pCountTie_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:39.921741+00:00
-- url     : https://prove2.me/submissions/db4943c3-9313-496c-aed9-4069dcbc474f

import Mathlib
import Definitions.hex_ce.hex_f9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsLab
import Definitions.hex_c9.hex_96.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsPCount
import Theorems.hex_09.hex_10.Thm_Formalism_L2_SG_Pf_AllRowsPCount_isCountIdem_cyl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsPCount
open Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {D : Formalism.BasicNotions.D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.AllRowsPCount
theorem _root_.solution (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ) (hψ₀ : ∀ k, ψ₀ k ≠ 1)
    (hL : Formalism.L2.SG.AllRowsOf.RowsLab X) :
    Formalism.MainNotions.N.CylinderCountFamily.PCountTie D (Formalism.L2.SG.Pf.AllRowsClosed.allRowsOfL X ψ₀ hψ₀ hL).toAt :=
  fun k S => Or.inr (Formalism.L2.SG.Pf.AllRowsPCount.isCountIdem_cyl X k S)
end Formalism.L2.SG.Pf.AllRowsPCount
