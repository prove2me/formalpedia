-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.DimF.le_add_one_of_add_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:44.53359+00:00
-- url     : https://prove2.me/submissions/65b09d3d-412b-4b01-981a-8eb5a96fc3d9

import Definitions.hex_78.hex_5b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAC
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_ac.hex_1c.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_IsCMOfIsRegularLocalRing
import Definitions.hex_ce.hex_6a.Def_ReciprocityTheory_CommutativeAlgebra_SaturatedChains_RingKrullDimLocalizationQuotientEqHeight
import Definitions.hex_cf.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSuppAB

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
theorem _root_.solution (a b D : WithBot ℕ∞) (x c : ℕ∞) (hx : x ≠ ⊤) (hc : c ≤ 1)
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hD : D ≠ ⊤) (h1 : a + x = D) (h2 : b + ((x + c : ℕ∞) : WithBot ℕ∞) = D) :
    a ≤ b + 1 := by
  lift a to ℕ∞ using ha
  lift b to ℕ∞ using hb
  subst h1
  have h2' : b + (x + c) = a + x := by exact_mod_cast h2
  have hD' : a + x ≠ ⊤ := by
    intro h; apply hD; rw [← WithBot.coe_add, h] <;> rfl
  have ha' : a ≠ ⊤ := fun h => hD' (by rw [h, top_add])
  have hb' : b ≠ ⊤ := fun h => hD' (by rw [← h2', h, top_add])
  have hc' : c ≠ ⊤ := ne_top_of_le_ne_top (by simp) hc
  lift a to ℕ using ha'
  lift b to ℕ using hb'
  lift x to ℕ using hx
  lift c to ℕ using hc'
  have hc2 : c ≤ 1 := by exact_mod_cast hc
  have h3 : b + (x + c) = a + x := by exact_mod_cast h2'
  have h4 : a ≤ b + 1 := by omega
  exact_mod_cast h4
end ReciprocityTheory.ChartRestriction.G.Geo.DimF
