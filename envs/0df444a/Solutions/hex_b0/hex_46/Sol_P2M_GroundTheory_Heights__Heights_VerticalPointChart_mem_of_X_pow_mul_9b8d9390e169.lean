-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_of_X_pow_mul_9b8d9390e169
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:35:20.67768+00:00
-- url     : https://prove2.me/submissions/a41f8c2f-55b8-4169-8eb9-c06746b20835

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
omit [Fintype T]
namespace GroundTheory.Heights₂.Heights.VerticalPointChart
theorem _root_.solution {W : Ideal (MRing (fun _ : Unit => T))} (hWp : W.IsPrime) {t : T}
    (ht : (X ⟨(), t⟩ : MRing (fun _ : Unit => T)) ∉ W) {n : ℕ} {f : MRing (fun _ : Unit => T)}
    (h : X ⟨(), t⟩ ^ n * f ∈ W) : f ∈ W :=
  (hWp.mem_or_mem h).resolve_left fun h' => ht (hWp.mem_of_pow_mem _ h')
end GroundTheory.Heights₂.Heights.VerticalPointChart
