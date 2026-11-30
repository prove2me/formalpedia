-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_unitaryAct_mk_d923408332ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:18:58.713052+00:00
-- url     : https://prove2.me/submissions/5286ac3c-5773-4146-9e6e-a81d5029ffa1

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
theorem _root_.solution (U : Matrix.unitaryGroup (Fin (N + 1)) ℂ) (v : Fin (N + 1) → ℂ) (hv : v ≠ 0) :
    unitaryAct U (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (Matrix.toLin' (U : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) v)
        (fun h0 => hv (unitary_injective U (by rw [h0, map_zero]))) := rfl
end GroundTheory.Heights₂.Heights.CP
