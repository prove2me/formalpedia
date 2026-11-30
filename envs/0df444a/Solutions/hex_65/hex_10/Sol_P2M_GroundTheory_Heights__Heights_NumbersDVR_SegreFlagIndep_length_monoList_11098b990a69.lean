-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_length_monoList_11098b990a69
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T18:19:37.90637+00:00
-- url     : https://prove2.me/submissions/8a26fb3c-5dee-4fc7-8c6f-c20188bc20cf

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {K : Type}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
theorem _root_.solution {N : ℕ} (d : Fin N → K → ℤ) (α : Fin N →₀ ℕ) :
    (monoList d α).length = α.degree := by
  rw [Finsupp.degree_eq_sum]
  simp [monoList, List.length_flatMap, Fin.sum_univ_def]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
