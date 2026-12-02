-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ObjectsChow_divSupp_X_aa0b689a50fa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:05:45.196256+00:00
-- url     : https://prove2.me/submissions/d4fd700d-d7b7-4e9d-b1c8-098c62230dc1

import Mathlib
import Definitions.hex_7f.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeSection
import Definitions.hex_67.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsChowDegreeClosedPoint
import Definitions.hex_18.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsReductionModP
import Definitions.hex_5c.hex_11.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsSectionCycleModP
import Definitions.hex_12.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPointLengthModP
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_b8.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PChowDegreeGeoNum
import Theorems.hex_b3.hex_07.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_isMultiHomog_X_a7c2ed466746
import Theorems.hex_98.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_Geo_dim_quot_minimal_add_one
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes
import Theorems.hex_69.hex_06.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_G_Geo_withBot_eq_of_add_one_58e311162724b416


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.ObjectsChow
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsMultiProjPrime geoNum divSupp multAt)
namespace GroundTheory.Heights₂.Heights.ObjectsChow
theorem _root_.solution {n e : ℕ} {W W' : Ideal (MRing (PBlk n))} {i : Fin n} (hW : IsMultiProjPrime W)
    (hdim : ringKrullDim (MRing (PBlk n) ⧸ W) = ((e + 1 + 1 : ℕ) : WithBot ℕ∞))
    (hi : (X ⟨(), i⟩ : MRing (PBlk n)) ∉ W) (hW' : W' ∈ divSupp W (X ⟨(), i⟩)) :
    IsMultiProjPrime W' ∧ W ≤ W' ∧ ringKrullDim (MRing (PBlk n) ⧸ W') = ((e + 1 : ℕ) : WithBot ℕ∞) := by
  have := hW.1
  refine ⟨⟨hW'.1.1.1, ReciprocityTheory.ChartRestriction.G.Geo.isMultiHomogIdeal_of_mem_minimalPrimes hW.2.1 (isMultiHomog_X i)
    hW'.1, hW'.2⟩, le_sup_left.trans hW'.1.1.2, ?_⟩
  exact ReciprocityTheory.ChartRestriction.G.Geo.withBot_eq_of_add_one
    ((ReciprocityTheory.ChartRestriction.G.Geo.dim_quot_minimal_add_one W W' _ hi hW'.1).trans hdim)
end GroundTheory.Heights₂.Heights.ObjectsChow
