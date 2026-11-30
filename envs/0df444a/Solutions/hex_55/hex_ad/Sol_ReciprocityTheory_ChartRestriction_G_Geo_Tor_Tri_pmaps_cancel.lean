-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.Tri.pmaps_cancel
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T12:31:54.093362+00:00
-- url     : https://prove2.me/submissions/47592337-ac01-4b30-a7af-0297654bf276

import Definitions.hex_a9.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArcSt
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq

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
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X X' X'' : Scheme.{0}} {L : LB X} {L' : LB X'} {L'' : LB X''} {F : X' ⟶ X} {F' : X'' ⟶ X'}
variable {w : LB.Iso L' (L.pull F)} {w' : LB.Iso L'' (L'.pull F')} {w'' : LB.Iso L'' (L.pull (F' ≫ F))}
variable {K : Type} [Fintype K] {Y Y' Y'' : Scheme.{0}} {φ : K → (Y ⟶ X)} {φ' : K → (Y' ⟶ X')} {φ'' : K → (Y'' ⟶ X'')}
  {ε : K → ℤ} {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L' φ' ε)} {t'' : LB.Gen (LB.LinComb L'' φ'' ε)}
  {h : Y' ⟶ Y} {h' : Y'' ⟶ Y'}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Tri
theorem _root_.solution (T : Tri w w' w'') (hL : L.IsLB) (hc : ∀ k, φ'' k ≫ F' = h' ≫ φ' k)
    (H : PMaps w φ' φ ε t' t h) (H'' : PMaps w'' φ'' φ ε t'' t (h' ≫ h)) : PMaps w' φ'' φ' ε t'' t' h' := by
  intro Z r z p q hp hq
  choose j hj using fun k => exists_chart hL (F (F' (φ'' k (r z))))
  have hj' : ∀ k, F (φ' k ((r ≫ h') z)) ∈ L.U (j k) := fun k => by
    rw [Scheme.Hom.comp_apply, pt_eq hc]; exact hj k
  have hp' : ∀ k, φ' k ((r ≫ h') z) ∈ L'.U (p k) := fun k => by
    rw [Scheme.Hom.comp_apply, pt_eq hc]; exact hp k
  have e1 := H Z (r ≫ h') z j p hj' hp'
  have e2 := H'' Z r z j q hj hq
  rw [Category.assoc, e2, T.prod hc Z r z j p q hj hp hq, mul_assoc] at e1
  exact (mul_left_cancel e1).symm
end Tri
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
