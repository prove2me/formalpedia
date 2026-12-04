-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsWt.T_conj_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:06:39.185483+00:00
-- url     : https://prove2.me/submissions/484a67e8-b69d-455c-8986-e79fac9b0615

import Mathlib
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsWt
open Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsTr
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (kk s : ℕ) (c : ZMod g) (hc : c ≠ 0)
include hc
namespace Formalism.L2.SG.Pf.AllRowsWt
theorem _root_.solution (u : GL (Fin N) (ZMod g)) :
    (((T kk s c hc)⁻¹ * u * T kk s c hc : GL (Fin N) (ZMod g)) : Matrix (Fin N) (Fin N) (ZMod g)) =
      diagonal (fun i : Fin N => (tN kk s c i)⁻¹) * (u : Matrix (Fin N) (Fin N) (ZMod g)) *
        diagonal (fun i : Fin N => tN kk s c i) := rfl
end Formalism.L2.SG.Pf.AllRowsWt
