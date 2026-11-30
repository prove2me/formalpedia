-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_isFractionRing_chartRingZ_ea6f2a6f13c3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:36:54.9981+00:00
-- url     : https://prove2.me/submissions/e2ea9317-53a8-4187-a6d7-b01bf5dedeed

import Mathlib
import Definitions.hex_95.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNormalLocusRep
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Definitions.hex_60.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PConeTrdeg
import Definitions.hex_c0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_FiniteIntegralClosureCharZero
import Definitions.hex_58.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNormalLocusRep
import Theorems.hex_53.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NormalLocusRep_aeval_mul_zpow_mem_3db32ae494f0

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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NormalLocusRep
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.NormalLocusRep
theorem _root_.solution (y : (Σ k, ι k) → Ω) (hbir : Birational y) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) : IsFractionRing (chartRingZ y c) Ω := by
  refine IsFractionRing.of_field (chartRingZ y c) Ω fun z => ?_
  obtain ⟨d, g, h, hg, hh, hh0, hgh⟩ := hbir z
  have hP : (∏ k, y ⟨k, c k⟩ ^ (-(d k : ℤ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => zpow_ne_zero _ (hc k)
  refine ⟨⟨_, aeval_mul_zpow_mem y c hg⟩, ⟨_, aeval_mul_zpow_mem y c hh⟩, ?_⟩
  change z = aeval y g * _ / (aeval y h * _)
  rw [hgh, mul_assoc, mul_div_assoc, div_self (mul_ne_zero hh0 hP), mul_one]
end GroundTheory.Heights₂.Heights.HilbertSamuel.NormalLocusRep
