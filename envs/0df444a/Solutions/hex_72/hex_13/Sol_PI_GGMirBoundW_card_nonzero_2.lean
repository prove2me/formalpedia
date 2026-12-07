-- Prove2me | solution 2 for PI.GGMirBoundW.card_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:47:03.750005+00:00
-- url     : https://prove2.me/submissions/31167ab9-db82-49f4-846f-7a3e929e88d2

import Mathlib
import Definitions.hex_7e.hex_42.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_Development
import Definitions.hex_15.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_LastRowMul
import Definitions.hex_05.hex_04.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MirabolicBound_CardNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.GGMirBoundW
open Finset Matrix Formalism.L2.SG.GGMirabolic
noncomputable section
open Classical
theorem solution (F : Type) [Field F] [Fintype F] (m : ℕ) :
    Fintype.card {r : Fin m → F // r ≠ 0} = Fintype.card F ^ m - 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
