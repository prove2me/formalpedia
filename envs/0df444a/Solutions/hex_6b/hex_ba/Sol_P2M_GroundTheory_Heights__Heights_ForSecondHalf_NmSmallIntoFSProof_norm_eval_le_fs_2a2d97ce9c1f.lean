-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_norm_eval_le_fs_2a2d97ce9c1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:15.61558+00:00
-- url     : https://prove2.me/submissions/d07c0592-a57a-4a82-9c67-9e78f608adba

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
import Theorems.hex_ff.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_exists_max_coord_10e9d24c282b
import Theorems.hex_a6.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_prod_le_fsH_pow_00fa2c4a48e9
import Theorems.hex_fc.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_coeffNorm_nonneg_c2b85fb1c0f0
import Theorems.hex_ea.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45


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
theorem _root_.solution {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) {G : MRing ι} {d : ℕ}
    (hG : IsMultiHomog G (fun _ => d)) :
    ‖eval z (map (Int.castRingHom ℂ) G)‖ ≤ coeffNorm G * (fsH ι).h z ^ d := by
  obtain ⟨c, hc⟩ := exists_max_coord z hz
  exact (norm_eval_le hc hG).trans (mul_le_mul_of_nonneg_left (prod_le_fsH_pow z c d) (coeffNorm_nonneg G))
end GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
