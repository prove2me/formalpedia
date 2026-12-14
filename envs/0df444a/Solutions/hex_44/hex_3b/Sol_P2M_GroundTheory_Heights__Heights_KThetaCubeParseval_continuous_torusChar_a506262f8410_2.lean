-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_KThetaCubeParseval_continuous_torusChar_a506262f8410
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:48.29719+00:00
-- url     : https://prove2.me/submissions/aa63a747-fdec-438f-898e-83afaa3f2645

import Mathlib
import Definitions.hex_6f.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsTheta
import Definitions.hex_ba.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PThetaCubeParseval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Real ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.KThetaCubeParseval
theorem solution {g : ℕ} (m : Fin g → ℤ) : Continuous (torusChar m) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold torusChar; first | fun_prop | continuity | measurability | simp_all | aesop)
