-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_prod_le_fsH_pow_00fa2c4a48e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:35:48.999059+00:00
-- url     : https://prove2.me/submissions/4c94e9fc-4474-46eb-bfac-65ab4685079c

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
import Theorems.hex_db.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_fsH_h_eq_3c76dedb4263
import Theorems.hex_6d.hex_86.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_coord_le_fs_003e29c2b775

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
theorem _root_.solution (z : (Σ k, ι k) → ℂ) (c : ∀ k, ι k) (d : ℕ) :
    ∏ k, ‖z ⟨k, c k⟩‖ ^ d ≤ (fsH ι).h z ^ d := by
  rw [fsH_h_eq, ← Finset.prod_pow]
  exact Finset.prod_le_prod (fun k _ => pow_nonneg (norm_nonneg _) _) fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (coord_le_fs z k (c k)) d
end GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
