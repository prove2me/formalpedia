-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_CP_exists_supNorm_eq_a47e2e6bdba0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:44:19.615604+00:00
-- url     : https://prove2.me/submissions/dc39b027-008f-43ab-a3e6-de410fd83116

import Mathlib
import Definitions.hex_cb.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyIntegral
import Definitions.hex_c4.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyChern
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Theorems.hex_e6.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_fsNormPoly_34a9669c2a23
import Theorems.hex_35.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_CP_fsNormPoly_le_supNorm_5e327f6ee7e3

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
    ∃ x : CP N, fsNormPoly n P x = supNorm n P := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := CP N))
    (continuous_fsNormPoly (N := N) hP).continuousOn
  refine ⟨x, le_antisymm (fsNormPoly_le_supNorm hP x) (ciSup_le fun y => hx (mem_univ y))⟩
end GroundTheory.Heights₂.Heights.CP
