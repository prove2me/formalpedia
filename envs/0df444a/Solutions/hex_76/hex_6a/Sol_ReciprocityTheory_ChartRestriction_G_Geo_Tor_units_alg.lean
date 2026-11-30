-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.units_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:31:23.631071+00:00
-- url     : https://prove2.me/submissions/f55be8a7-153c-481f-ad99-13f159f68e49

import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {G : Type} [CommGroup G] {g1 g2 g3 g4 g5 W1 W2 d1 d2 u l0 lI l2 : G} (T1 : W1 = g1 * d1)
    (T2 : W2 = g3 * d2) (E : W1 = W2) (U1 : d1 * u = g2 * l0) (U2 : d2 * u = g4 * l2) (A : g5 = l2 * lI)
    (I : l0 * lI = 1) : g1 * g2 = g3 * g4 * g5 := by
  subst T1 T2 A
  obtain rfl : lI = l0⁻¹ := eq_inv_of_mul_eq_one_right I
  obtain rfl : g2 = d1 * u * l0⁻¹ := eq_mul_inv_of_mul_eq U1.symm
  obtain rfl : g4 = d2 * u * l2⁻¹ := eq_mul_inv_of_mul_eq U2.symm
  obtain rfl : g1 = g3 * d2 * d1⁻¹ := eq_mul_inv_of_mul_eq E
  group
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
