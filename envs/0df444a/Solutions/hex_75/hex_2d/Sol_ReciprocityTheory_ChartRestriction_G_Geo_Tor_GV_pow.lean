-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.GV.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:58:18.336967+00:00
-- url     : https://prove2.me/submissions/8e164aeb-8a1e-43c6-b138-9ce49146192d

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Theorems.hex_b3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_mul
import Theorems.hex_5a.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_inv
import Theorems.hex_98.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_inv
import Theorems.hex_7e.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_mul
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul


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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {X Y Y' : Scheme.{0}} (M : LB X)
variable {M} {F F' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U} {v v'}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GV
theorem _root_.solution (a : GV M F v) (n : ℕ) : GV M (fun U _ h => F U h ^ n) fun Z r z J => v Z r z J ^ n := by
  have key : ∀ {G G' : ∀ (U : Type) [CommGroup U], ((Y ⟶ X) → U) → U}
      {w w' : ∀ (Z : Scheme.{0}) (_ : Z ⟶ Y) (z : Z) (_ : (Z ⟶ X) → M.ι), (Z.presheaf.stalk z)ˣ},
      GV M G w → G = G' → w = w' → GV M G' w' := by
    intro G G' w w' h hG hw
    subst hG
    subst hw
    exact h
  induction n with
  | zero =>
    refine key (a.mul a.inv) ?_ ?_
    · funext U inst h
      exact (mul_inv_cancel _).trans (pow_zero _).symm
    · funext Z r z J
      exact (mul_inv_cancel _).trans (pow_zero _).symm
  | succ n ih =>
    refine key (ih.mul a) ?_ ?_
    · funext U inst h
      exact (pow_succ _ _).symm
    · funext Z r z J
      exact (pow_succ _ _).symm
end GV
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
