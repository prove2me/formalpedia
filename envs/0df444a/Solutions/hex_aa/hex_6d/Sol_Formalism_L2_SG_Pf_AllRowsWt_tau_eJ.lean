-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsWt.tau_eJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:39:21.416307+00:00
-- url     : https://prove2.me/submissions/f0043988-4786-4f4b-b3ed-5aa7945e8ed0

import Mathlib
import Definitions.hex_c5.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsTr
import Definitions.hex_bc.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_AllRowsOf
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Theorems.hex_0b.hex_5c.Thm_Formalism_L2_SG_Pf_AllRowsWt_eJ_selfadj
import Theorems.hex_1c.hex_13.Thm_Formalism_L2_SG_Pf_AllRowsTr_tau_proj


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
variable {g : ℕ} [Fact g.Prime] {N kk s : ℕ}
namespace Formalism.L2.SG.Pf.AllRowsWt
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) (e : MonoidAlgebra ℂ (GL (Fin N) (ZMod g))) (he : e * e = e)
    (hc : ∀ y, e * y = y * e) (hse : conjA e = e) :
    (eJ g N kk s ψ * e).coeff 1 = ((∑ h, Complex.normSq ((eJ g N kk s ψ * e).coeff h) : ℝ) : ℂ) := by
  exact tau_proj _ _ (AllRowsOf.eJ_idem g N kk s ψ) (eJ_selfadj ψ) he hc hse
end Formalism.L2.SG.Pf.AllRowsWt
