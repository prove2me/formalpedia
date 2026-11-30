-- Prove2me | solution 1 for GlobalTheory.T.sizes_host_degree_and_log_q_and_conductor_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:36.915806+00:00
-- url     : https://prove2.me/submissions/9483c7e0-6997-459f-a1a8-c0df39f3dfe1

import Mathlib
import Definitions.hex_17.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowPrimesConductor
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_2f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowPrimesConductorStatement
import Theorems.hex_c9.hex_b7.Thm_GlobalTheory_EX_szRow_primes_conductor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SzRow (fun C D L => (L.sc.x ^ (2 * L.Ct + 5) < (D.host.q : ℝ) ∧ L.sc.x ^ (2 * L.Ct + 5) < (D.host.d : ℝ)) ∧ (L.sc.x ^ (L.sc.ez / 6) ≤ Real.log D.host.q) ∧ (|L.logDerivativeAtOne| ≤ L.sc.x ^ L.sc.eps) ∧ ((condE D : ℝ) ^ 36 * (D.R.t : ℝ) ^ 150 ≤ L.sc.b ^ ((1 : ℝ) / 2)) ∧ (Real.log D.host.pde ≤ L.sc.L ∧ Real.log D.host.pde' ≤ L.sc.L)) := by
  first | exact @GlobalTheory.EX.szRow_primes_conductor | exact GlobalTheory.EX.szRow_primes_conductor | (intros; apply GlobalTheory.EX.szRow_primes_conductor <;> assumption)
end _root_.GlobalTheory.T
