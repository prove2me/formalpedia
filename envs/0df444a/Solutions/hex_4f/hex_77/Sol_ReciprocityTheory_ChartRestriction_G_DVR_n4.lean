-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.n4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:42:17.445667+00:00
-- url     : https://prove2.me/submissions/76272f00-4dce-4576-9f34-127286a346ca

import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_45.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GsScalJFK
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_46.hex_ae.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_BOfNsmulLeft
import Theorems.hex_bd.hex_1b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_vge_of_zero
import Theorems.hex_59.hex_21.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_valuation_ge_at_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing QForm
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution : ValuationBoundAtZero := by
  intro V _ _ _ ϖ hϖ D Q _ F _ _ v hv m _ R' β s hsupp hnu w hw q hq
  classical
  obtain ⟨x, hx, hsum⟩ := hw
  have hxq : ∀ α, ((q : ℚ) : WithTop ℚ) ≤ v (x α) := by
    intro α
    by_cases h : ∃ z, α = β + R' • z
    · obtain ⟨z, rfl⟩ := h
      have h1 := GC.valuation_ge_at_zero hϖ hv (hnu (β + R' • z)) (hx _)
      refine le_trans (WithTop.coe_le_coe.2 ?_) h1
      rw [zero_add]; exact hq z
    · push Not at h
      exact GC.valuation_ge_at_zero hϖ hv (vge_of_zero (v := v) (hsupp α h) q) (hx α)
  obtain ⟨S, hS⟩ := hsum q
  have h1 := hS S le_rfl
  have h2 : ((q : ℚ) : WithTop ℚ) ≤ v (∑ α ∈ S, x α) := AddValuation.map_le_sum v fun α _ => hxq α
  have h3 := AddValuation.map_le_add v h1 h2
  rwa [sub_add_cancel] at h3
end ReciprocityTheory.ChartRestriction.G.DVR
