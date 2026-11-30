-- Prove2me | solution 1 for PI.NRCW.sgUp_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:34:33.353578+00:00
-- url     : https://prove2.me/submissions/106e7e29-aac5-44fa-b37a-164897c0d585

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_7f.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_IsLoUniConjTranspose
import Theorems.hex_af.hex_8a.Thm_PI_NRCW_sgUp_mul
import Theorems.hex_47.hex_e5.Thm_PI_NRCW_sgUp_one
import Theorems.hex_16.hex_c3.Thm_PI_NRCW_isUpUni_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open Formalism.MainNotions.S PI.PairValDefs Matrix
variable {K : Type} [Field K] [NumberField K]
namespace PI.NRCW
theorem _root_.solution {N : ℕ} {U : Matrix (Fin N) (Fin N) K} (hU : IsUpUni U) : sgUp U⁻¹ = - sgUp U := by
  obtain ⟨hI, hmul⟩ := isUpUni_inv hU
  have hs := sgUp_mul hU hI
  rw [hmul, sgUp_one] at hs
  linear_combination -hs
end PI.NRCW
