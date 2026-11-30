-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointChart_mem_chartPrimeB_710d15333908
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:37:11.01105+00:00
-- url     : https://prove2.me/submissions/29d64982-a4f6-4386-b8c2-405650b043cc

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
theorem _root_.solution {y : (Σ _ : Unit, T) → K'} {t : T} {W : Ideal (MRing (fun _ : Unit => T))}
    {hyt : y ⟨(), t⟩ ≠ 0} {b : curveRing y} : b ∈ chartPrimeB y t W hyt ↔ (b : K') ∈ chartPrime y t W :=
  Iff.rfl
end GroundTheory.Heights₂.Heights.VerticalPointChart
