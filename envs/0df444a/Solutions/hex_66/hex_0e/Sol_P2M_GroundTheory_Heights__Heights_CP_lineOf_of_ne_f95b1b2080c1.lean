-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_lineOf_of_ne_f95b1b2080c1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:24:50.434235+00:00
-- url     : https://prove2.me/submissions/e4a39614-c664-4599-bffd-b6aae57699ea

import Mathlib
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements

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
open scoped LinearAlgebra.Projectivization ComplexConjugate Matrix ENNReal
open MeasureTheory Set MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.CP
variable {N : ℕ}
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) : lineOf v = Projectivization.mk ℂ v hv :=
  dif_neg hv
end GroundTheory.Heights₂.Heights.CP
