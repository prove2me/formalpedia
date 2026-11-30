-- Prove2me | solution 1 for SumProduct.torsion_eq_pm_one_of_totallyReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:59:03.685837+00:00
-- url     : https://prove2.me/submissions/2b04ca51-f09c-4212-84fa-ec7e5458cd5f

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_0a.hex_44.Def_SumProduct_Blichfeldt
import Definitions.hex_65.hex_0c.Def_SumProduct_UnitSeparation
import Definitions.hex_e1.hex_b5.Def_SumProduct_GoldenRatio
import Definitions.hex_19.hex_6b.Def_SumProduct_CubeSectionHensley
import Definitions.hex_99.hex_51.Def_SumProduct_MultiplicativeCount
import Theorems.hex_d4.hex_29.Thm_SumProduct_mem_boxMult
import Theorems.hex_de.hex_2e.Thm_SumProduct_mem_cubeSection
attribute [local simp] SumProduct.mem_boxMult
attribute [local simp] SumProduct.mem_cubeSection



set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
open scoped Classical
open NumberField NumberField.Units NumberField.InfinitePlace
set_option backward.isDefEq.respectTransparency false
namespace SumProduct
theorem _root_.solution {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (x : torsion K) :
    (x : (𝓞 K)ˣ) = 1 ∨ (x : (𝓞 K)ˣ) = -1 := by
  by_cases! hc : 2 < orderOf (x : (𝓞 K)ˣ)
  · rw [← orderOf_units, ← orderOf_submonoid] at hc
    have hz := IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt hc (IsPrimitiveRoot.orderOf (x.1 : K))
    have hpos : 0 < nrRealPlaces K := by
      have h0 : nrComplexPlaces K = 0 := IsTotallyReal.nrComplexPlaces_eq_zero (K := K)
      have hcard := card_eq_nrRealPlaces_add_nrComplexPlaces K
      have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
      omega
    omega
  · interval_cases hi : orderOf (x : (𝓞 K)ˣ)
    · linarith [orderOf_pos_iff.2 ((CommGroup.mem_torsion x.1).1 x.2)]
    · exact Or.intro_left _ (orderOf_eq_one_iff.1 hi)
    · rw [← orderOf_units, CharP.orderOf_eq_two_iff 0 (by decide)] at hi
      simp [← Units.val_inj, Units.val_neg, Units.val_one, hi]
end SumProduct
