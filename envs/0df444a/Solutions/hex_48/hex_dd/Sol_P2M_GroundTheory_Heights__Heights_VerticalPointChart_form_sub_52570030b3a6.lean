-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointChart_form_sub_52570030b3a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:52:27.055132+00:00
-- url     : https://prove2.me/submissions/5e9cb239-092d-4e88-9734-978eecbe8d88

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_fc.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CharacterNondegenerate
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_09.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointChart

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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointChart
variable {T : Type} [Fintype T] {K' : Type} [Field K']
namespace GroundTheory.Heights₂.Heights.VerticalPointChart
theorem _root_.solution {f g : MRing (fun _ : Unit => T)} {a : ℕ} (hf : IsMultiHomog f (fun _ => a))
    (hg : IsMultiHomog g (fun _ => a)) : IsMultiHomog (f - g) (fun _ => a) := by
  rw [sub_eq_add_neg]
  refine form_add hf ?_
  intro m hm
  rw [support_neg] at hm
  exact hg m hm
end GroundTheory.Heights₂.Heights.VerticalPointChart
