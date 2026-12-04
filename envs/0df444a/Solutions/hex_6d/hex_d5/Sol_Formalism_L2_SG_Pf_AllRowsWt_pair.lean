-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsWt.pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:17:11.026678+00:00
-- url     : https://prove2.me/submissions/77b8913a-ebec-40b2-98dd-b589aae45b1a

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
variable {g : ℕ} [Fact g.Prime] {N : ℕ} (kk s : ℕ) (c : ZMod g)
namespace Formalism.L2.SG.Pf.AllRowsWt
theorem _root_.solution (hc : c ≠ 0) {a b : ℕ} (h : posN kk s b = posN kk s a + 1) : (tN kk s c a)⁻¹ * tN kk s c b = c := by
  unfold tN
  rw [h, pow_succ, inv_mul_cancel_left₀ (pow_ne_zero _ hc)]
end Formalism.L2.SG.Pf.AllRowsWt
