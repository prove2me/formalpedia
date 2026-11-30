-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_isWeightedHomogeneous_of_isMultiHomog_b27d5785f154
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:14.96174+00:00
-- url     : https://prove2.me/submissions/21c0208f-feaf-4047-ad07-0f69e71dab09

import Mathlib
import Definitions.hex_55.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegree
import Definitions.hex_ae.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageHilb
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
import Theorems.hex_79.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageHilb_weight_blockWeight_apply_c0e377029e5d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial BlockImageHilb
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegree
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  [CharZero Ω]
omit [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegree
theorem _root_.solution {f : MvPolynomial (Σ k, ι k) ℚ} {a : K → ℕ}
    (hf : IsMultiHomog f a) : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a := by
  intro m hm
  funext k
  rw [weight_blockWeight_apply]
  exact hf m (mem_support_iff.mpr hm) k
end GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegree
