-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_isMultiHomogIdeal_comap_ce9431048c89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:36:51.824651+00:00
-- url     : https://prove2.me/submissions/b0b27ac0-e20a-43e9-bd02-4a658f48892b

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b5.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefAmpleFibre
import Definitions.hex_54.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKleimanScheme
import Definitions.hex_90.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleFibre
import Theorems.hex_ec.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefAmpleFibreAlt_map_weightedHomogeneousComponent_c891b392eeaa
import Theorems.hex_f1.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomogIdeal_iff_08bad36ad538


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {R S : Type} [CommRing R] [CommRing S]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
theorem _root_.solution (f : R →+* S) {W : Ideal (MRingOver S ι)} (hW : IsMultiHomogIdeal W) :
    IsMultiHomogIdeal (W.comap (MvPolynomial.map f)) := by
  classical
  have hW' := (Bridge.isMultiHomogIdeal_iff (R := S) W).mpr hW
  refine (Bridge.isMultiHomogIdeal_iff (R := R) _).mp fun g hg b => ?_
  rw [Ideal.mem_comap, ← map_weightedHomogeneousComponent]
  exact hW' _ hg b
end GroundTheory.Heights₂.Heights.HilbertSamuel.NefAmpleFibreAlt
