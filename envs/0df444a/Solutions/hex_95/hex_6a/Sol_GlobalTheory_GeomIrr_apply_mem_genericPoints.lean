-- Prove2me | solution 1 for GlobalTheory.GeomIrr.apply_mem_genericPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:15:07.73689+00:00
-- url     : https://prove2.me/submissions/30b9e900-2021-46e8-919d-1ad9a691154d

import Mathlib
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_81.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHSup
import Definitions.hex_00.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DivFinOfLawA3
import Definitions.hex_92.hex_f2.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnTrdegOf
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_04.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralRatZetaOfCoeff
import Definitions.hex_58.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CompNonemptyFiniteGenFrTrdeg
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_69.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIsOpenImmersionIsStandardSmoothOfRelativeD
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.GeomIrr
open AlgebraicGeometry CategoryTheory Limits
namespace GlobalTheory.GeomIrr
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f] (Z : Set X)
    (hZ : Z ∈ irreducibleComponents X) : f (hZ.1 : IsIrreducible Z).genericPoint ∈ genericPoints Y := by
  have hg := (hZ.1 : IsIrreducible Z).isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
  have hx : ∀ y : X, y ⤳ (hZ.1 : IsIrreducible Z).genericPoint → y = (hZ.1 : IsIrreducible Z).genericPoint := by
    intro y hy
    have h1 : Z ⊆ closure {y} := by
      rw [← hg.def]
      exact specializes_iff_closure_subset.mp hy
    have h2 : closure {y} ⊆ Z := hZ.2 isIrreducible_singleton.closure h1
    exact (hy.antisymm (hg.specializes (h2 (subset_closure rfl)))).eq
  refine ⟨isIrreducible_singleton.closure, fun T hT hle => ?_⟩
  have hT' := hT.isGenericPoint_genericPoint_closure
  have hs : hT.genericPoint ⤳ f (hZ.1 : IsIrreducible Z).genericPoint :=
    hT'.specializes (subset_closure (hle (subset_closure rfl)))
  obtain ⟨y, hy, e⟩ := Flat.generalizingMap f hs
  rw [← hx y hy, e, hT'.def]
  exact subset_closure
end GlobalTheory.GeomIrr
