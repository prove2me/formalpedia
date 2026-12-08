-- Prove2me | solution 2 for Formalism.REAL.continuous_coeMatrix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:58.044762+00:00
-- url     : https://prove2.me/submissions/cdb0309e-2d68-48d0-af54-8aaf7218e35a

import Definitions.hex_44.hex_3c.Def_Formalism_RealPlaceAnalysis_UJLocCompact
import Definitions.hex_76.hex_fe.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInducingCoeMatrix
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
noncomputable section
open Formalism Formalism.REAL
theorem solution {n : ℕ} (ε : Fin n → Bool) : Continuous (coeMatrixAlt ε) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold coeMatrixAlt; first | fun_prop | continuity | measurability | simp_all | aesop)
