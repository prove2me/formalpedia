-- Prove2me | solution 1 for PI.AmpOrbQuot.ndiag_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:12:57.138207+00:00
-- url     : https://prove2.me/submissions/825f0138-f567-42db-8a00-1eb2630ab635

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_0d.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitQuotientTopology_IsClosedRStab
import Theorems.hex_e3.hex_d1.Thm_PI_AmpOrbQuot_ndiag_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpOrbQuot
open Formalism.QuantumDeterminants Formalism.MainNotions.S PI.AmpRootCommon
variable {k r : ℕ}
namespace PI.AmpOrbQuot
theorem _root_.solution {a b : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hA : a.BlockTriangular (nβ k r)) (hB : b.BlockTriangular (nβ k r)) (hDa : NDiag a) (hDb : NDiag b) :
    NDiag (a * b) := by
  intro i j hij hjr
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun l _ => ndiag_term hA hB hDa i j l hij hjr),
    ← Matrix.mul_apply, Matrix.one_mul]
  exact hDb i j hij hjr
end PI.AmpOrbQuot
