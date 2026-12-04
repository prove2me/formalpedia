-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomog_subst_5ba8123b46bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:24:53.216903+00:00
-- url     : https://prove2.me/submissions/25244017-1ffd-4814-b5c6-2e7d80879638

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_f0.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isMultiHomog_iff_e36aae3b9b6e
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_1c.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Bridge_isMultiHomog_iff_c75df70a60fa
import Theorems.hex_98.hex_23.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_isMultiHomog_iff_56fd6da73725
import Theorems.hex_ea.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_LatticeModel_isMultiHomog_iff_98f435e2c05f
import Theorems.hex_10.hex_06.Thm_P2M_GroundTheory_Heights__Heights_isMultiHomog_iff_4e11cc8773b5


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
omit [DecidableEq T] [DecidableEq T₂]
namespace GroundTheory.Heights₂.Heights.IntegralCoordinateChange
theorem _root_.solution (M : Matrix T T₂ ℤ) {f : MRing (dualBlocks T₂)} {d : Unit → ℕ}
    (hf : Geo.IsMultiHomog f d) : Geo.IsMultiHomog (intCoordSubst M f) d := by
  rw [isMultiHomog_iff] at hf ⊢
  have h := hf.eval₂ (algebraMap ℤ (MRing (dualBlocks T))) (fun p => ∑ t, C (M t p.2) * X ⟨(), t⟩)
    (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ r)
    (fun p => IsHomogeneous.sum _ _ _ fun t _ => isHomogeneous_C_mul_X _ _)
  rw [one_mul] at h
  exact h
end GroundTheory.Heights₂.Heights.IntegralCoordinateChange
