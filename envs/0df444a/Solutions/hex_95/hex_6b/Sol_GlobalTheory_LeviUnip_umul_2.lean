-- Prove2me | solution 2 for GlobalTheory.LeviUnip.umul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:15.350066+00:00
-- url     : https://prove2.me/submissions/b80fba7f-4c25-4234-86c1-89cc2f896e37

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStabilizerMulInvLeviComponentMemUnipotent
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ Jm_mul_self Jm_conjTranspose)
open GlobalTheory GlobalTheory.LeviUnip
variable {n n₀ a : ℕ} {j : Fin a → ℕ}
theorem solution {ε : Fin n → Bool} (g h : UJ ε) : uMat (g * h) = uMat g * uMat h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
