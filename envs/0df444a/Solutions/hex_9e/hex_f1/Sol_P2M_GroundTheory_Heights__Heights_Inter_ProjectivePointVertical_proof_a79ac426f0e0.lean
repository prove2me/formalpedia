-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_ProjectivePointVertical_proof_a79ac426f0e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T16:15:51.15286+00:00
-- url     : https://prove2.me/submissions/be883367-e563-4358-9386-c0a3e34685c6

import Mathlib
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_51.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsMultiHomogIdealChain
import Definitions.hex_64.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogFirstCoordinate
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_df.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_ContractRelevant
import Definitions.hex_fc.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContractedDim
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContracted
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Theorems.hex_f0.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_isMultiHomog_rename_075ef48305ef
import Theorems.hex_ad.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_geoNum_eq_zero_52542d4f6f7c
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open PointVertical
namespace GroundTheory.Heights₂.Heights.Inter
namespace ProjectivePointVertical
theorem _root_.solution
    (hGeo : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)], GeoNumStatement ι)
    (hR4 : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
      ExistsUniqueStatement F ι)
    (hPC : ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)], ProjContractStatement F ι ι') :
    ProjectivePointVertical.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' d n L L' t a hv hP' hP hdn hL ht htQ
  classical
  have hs : IsSectionOn P' (HermLine.sqMetric (ι := ι') (Function.extend κ a 0)) (rename v t) :=
    ⟨Function.extend κ a 0, fun _ => rfl, isMultiHomog_rename hv ht, htQ⟩
  unfold vertR
  refine finsum_mem_eq_zero_of_forall_eq_zero fun W hW => ?_
  obtain ⟨-, hvert⟩ := divSuppArith K' ι' P' n _ _ W hP' hs hW
  by_cases hh : IsHorizontal W
  · simp [hh]
  · obtain ⟨hWm, hpr, hWd⟩ := hvert hh
    have hPW : P' ≤ W := le_sup_left.trans hW.1.1.2
    have e : (fun j => (L' j).a) = fun j => pullDeg κ (L j).a := funext fun j => (hL j).1
    simp only [if_neg hh, e, geoNum_eq_zero hGeo hR4 hPC hv hP hdn hPW hWm hpr hWd (fun j => (L j).a)]
    simp
end ProjectivePointVertical
end GroundTheory.Heights₂.Heights.Inter
