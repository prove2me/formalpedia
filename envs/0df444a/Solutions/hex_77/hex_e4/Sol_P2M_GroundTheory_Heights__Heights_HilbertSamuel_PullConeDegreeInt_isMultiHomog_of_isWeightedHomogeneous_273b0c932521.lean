-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isMultiHomog_of_isWeightedHomogeneous_273b0c932521
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:48.922142+00:00
-- url     : https://prove2.me/submissions/52afdc76-407e-40b8-a32c-b87fa1a7e69e

import Mathlib
import Definitions.hex_f3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegreeInt
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
import Definitions.hex_fc.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegreeInt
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
theorem _root_.solution {f : MRing ι} {a : K → ℕ}
    (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a) : IsMultiHomog f a := by
  intro m hm k
  rw [← weight_blockWeight_apply, hf (mem_support_iff.mp hm)]
end GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
