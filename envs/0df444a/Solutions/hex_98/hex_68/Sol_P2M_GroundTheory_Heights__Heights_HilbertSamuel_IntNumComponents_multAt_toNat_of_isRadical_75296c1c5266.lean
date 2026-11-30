-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntNumComponents_multAt_toNat_of_isRadical_75296c1c5266
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:26:09.374504+00:00
-- url     : https://prove2.me/submissions/14160d8e-9f1e-43e8-a184-0ee1cbe75a8f

import Mathlib
import Definitions.hex_6c.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsIntNumComponents
import Definitions.hex_e6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturb
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_03.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterPCProof
import Definitions.hex_7c.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntNumComponents
import Theorems.hex_24.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_VerticalPartMultiplicity_length_localizedModule_quotient_981ab8107018
import Theorems.hex_1e.hex_49.Thm_P2M_GroundTheory_Heights__Heights_localMult_eq_one_of_isRadical_c91ebf588e5e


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.IntNumComponents
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.IntNumComponents
theorem _root_.solution {K : Type*} {ι : K → Type*} {J W : Ideal (MvPolynomial (Σ k, ι k) ℂ)}
    [W.IsPrime] (hJ : J.IsRadical) (hW : W ∈ J.minimalPrimes) : (NumbersDVR.multAt J W).toNat = 1 := by
  have h1 := localMult_eq_one_of_isRadical hJ hW
  unfold localMult at h1
  rw [dif_pos ‹W.IsPrime›] at h1
  unfold NumbersDVR.multAt
  rw [ObjectsChow.VerticalPartMultiplicity.length_localizedModule_quotient]
  exact h1
end GroundTheory.Heights₂.Heights.HilbertSamuel.IntNumComponents
