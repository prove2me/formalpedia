-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BH.VL.lintegral_lie_haar_nilradical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:58:52.174117+00:00
-- url     : https://prove2.me/submissions/f6f86d62-dbe9-4d30-aa60-8bab2b62aeee

import Mathlib
import Definitions.hex_9a.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHModel
import Definitions.hex_a9.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHDim
import Definitions.hex_17.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHVolLim
import Theorems.hex_74.hex_d3.Thm_Formalism_L2_SG_Pf_BH_VL_lie_haar_nilradical_eq_map_exp
import Theorems.hex_30.hex_6c.Thm_P2M_Formalism_L2_SG_Pf_BH_VL_meas_expL__5e9ef3be9f09

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.L2.SG.Pf.BH.VL
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH
variable {k r : ℕ}
namespace Formalism.L2.SG.Pf.BH.VL
theorem _root_.solution (G : Mt k r → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ n, G n ∂(Formalism.MainNotions.S.haarLie (Nset k r) 1) = ∫⁻ Y : Formalism.MainNotions.S.lieE (Nset k r), G (expL k r (Nset k r) Y) := by
  rw [lie_haar_nilradical_eq_map_exp]; exact lintegral_map hG meas_expL'
end Formalism.L2.SG.Pf.BH.VL
