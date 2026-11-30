-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_eq_of_forall_cross_da3bcf925686
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:23:38.112871+00:00
-- url     : https://prove2.me/submissions/1fcc1db2-cf7f-4d6a-b737-5a1d032655fc

import Mathlib
import Definitions.hex_ad.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAddBlockIsometric
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Definitions.hex_53.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSemilocRing
import Definitions.hex_cd.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_LiftOldChartMonomialMemPrimeCompl
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_ee.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAddBlockIsometric
import Theorems.hex_16.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_eq_zero_of_not_2148d1b1c194
import Theorems.hex_b6.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AddBlockIsometric_divCycle_apply_eq_of_cross_b2b040601a29
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded SectionPointValue
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
theorem _root_.solution (P : Ideal (MRing ι)) {f g : MRing ι}
    (h : ∀ W : Ideal (MRing ι), W.IsPrime → IsRelevant W → P ≤ W →
      ∃ f' g' : MRing ι, f' ∉ W ∧ g' ∉ W ∧ f * g' - f' * g ∈ P) :
    divCycle P f = divCycle P g := by
  ext W
  by_cases hW : W.IsPrime ∧ IsRelevant W ∧ P ≤ W
  · obtain ⟨hp, hr, hle⟩ := hW
    obtain ⟨f', g', hf', hg', hrel⟩ := h W hp hr hle
    exact divCycle_apply_eq_of_cross P hf' hg' hrel
  · rw [divCycle_eq_zero_of_not f hW, divCycle_eq_zero_of_not g hW]
end GroundTheory.Heights₂.Heights.HilbertSamuel.AddBlockIsometric
