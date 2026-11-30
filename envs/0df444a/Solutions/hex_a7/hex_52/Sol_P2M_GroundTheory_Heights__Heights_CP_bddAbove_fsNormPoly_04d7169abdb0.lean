-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_bddAbove_fsNormPoly_04d7169abdb0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:23.480882+00:00
-- url     : https://prove2.me/submissions/8bb2c5fe-030d-48cb-9240-16f0b11e1f99

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_81.hex_86.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_a24939f62a36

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
open scoped LinearAlgebra.Projectivization ContDiff
open MeasureTheory Topology Set MvPolynomial
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP
namespace GroundTheory.Heights₂.Heights.CP
theorem _root_.solution {n : ℕ} {P : MvPolynomial (Fin (N + 1)) ℂ} (hP : P.IsHomogeneous n) :
    BddAbove (range (fsNormPoly (N := N) n P)) :=
  ⟨_, forall_mem_range.mpr (fsNormPoly_le hP)⟩
end GroundTheory.Heights₂.Heights.CP
