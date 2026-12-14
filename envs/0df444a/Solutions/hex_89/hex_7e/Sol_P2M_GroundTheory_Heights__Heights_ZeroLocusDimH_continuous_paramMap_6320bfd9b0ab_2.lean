-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_ZeroLocusDimH_continuous_paramMap_6320bfd9b0ab
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:57.475965+00:00
-- url     : https://prove2.me/submissions/6fa164f6-32b1-4bcb-9d5e-2e739ff5f5e9

import Mathlib
import Definitions.hex_33.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_ZeroLocusDimHGeo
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
open Metric Filter Topology Finset
noncomputable section
open GroundTheory.Heights₂.Heights.ZeroLocusDimH
theorem solution {n r : ℕ} (π : Fin r → MvPolynomial (Fin n) ℂ) :
    Continuous (paramMap π) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold paramMap; first | fun_prop | continuity | measurability | simp_all | aesop)
