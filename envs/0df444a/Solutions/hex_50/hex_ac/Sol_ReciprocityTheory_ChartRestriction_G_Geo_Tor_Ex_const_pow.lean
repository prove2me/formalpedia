-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Ex.const_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:35:27.38507+00:00
-- url     : https://prove2.me/submissions/205d2efc-3d07-47cf-9823-0b33d347c0ee

import Definitions.hex_8f.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MoveQkCore
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_f5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsGenVal
import Theorems.hex_c2.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Ex_mul_const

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
variable {h : IsCub θ} {c : A}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Ex
theorem _root_.solution (x : U) (n : ℕ) : (⟨1, x⟩ : Ex h c) ^ n = ⟨1, x ^ n⟩ := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih => rw [pow_succ, ih, Ex.mul_const, pow_succ]
end Ex
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
