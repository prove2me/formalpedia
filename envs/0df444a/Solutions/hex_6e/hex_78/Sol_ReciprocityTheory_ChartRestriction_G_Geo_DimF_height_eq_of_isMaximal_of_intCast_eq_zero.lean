-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.DimF.height_eq_of_isMaximal_of_intCast_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:29:52.678841+00:00
-- url     : https://prove2.me/submissions/9f5c907d-f77b-44d5-815c-98969fb7933f

import Definitions.hex_78.hex_5b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAC
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_ac.hex_1c.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_IsCMOfIsRegularLocalRing
import Definitions.hex_ce.hex_6a.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_RingKrullDimLocalizationQuotientEqHeight
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB
import Theorems.hex_41.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_DimF_height_eq_of_isMaximal_of_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.DimF
namespace ReciprocityTheory.ChartRestriction.G.Geo.DimF
theorem _root_.solution {B : Type*} [CommRing B] [IsDomain B]
    [Algebra.FiniteType ℤ B] (n : ℤ) (hn0 : n ≠ 0) (hnB : (n : B) = 0)
    (M N : Ideal B) (hM : M.IsMaximal) (hN : N.IsMaximal) : M.height = N.height := by
  obtain ⟨p, hpC⟩ := CharP.exists B
  have hdvd : (p : ℤ) ∣ n := by
    first
      | exact (CharP.intCast_eq_zero_iff B p n).mp hnB
      | exact (CharP.int_cast_eq_zero_iff B p n).mp hnB
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp at hdvd
    exact hn0 hdvd
  have hp : p.Prime := (CharP.char_is_prime_or_zero B p).resolve_right hp0
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Algebra (ZMod p) B := ZMod.algebra B p
  haveI : Algebra.FiniteType (ZMod p) B := Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod p) B
  exact height_eq_of_isMaximal_of_field (k := ZMod p) M N hM hN
end ReciprocityTheory.ChartRestriction.G.Geo.DimF
