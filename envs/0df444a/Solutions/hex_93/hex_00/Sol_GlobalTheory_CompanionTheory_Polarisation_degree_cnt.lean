-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Polarisation.degree_cnt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:40:36.26435+00:00
-- url     : https://prove2.me/submissions/709dc457-5b4b-419e-80a8-3a829c834635

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_5a.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermOfCntEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Polarisation
theorem solution {ι : Type} {m : ℕ} (f : Fin m → ι) : (cnt f).degree = m := by
  classical
  simp [cnt, map_sum]
