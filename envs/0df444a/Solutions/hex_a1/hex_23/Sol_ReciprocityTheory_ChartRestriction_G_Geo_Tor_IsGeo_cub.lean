-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsGeo.cub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:40:09.075532+00:00
-- url     : https://prove2.me/submissions/fc37ef7a-027a-4e16-a7e0-523daada434e

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_84.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThMonoidFirstComponent
import Theorems.hex_12.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_theta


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} {T T' : Over S} (σ : T' ⟶ T) (z : T'.left)
  (J : (T'.left ⟶ A.left) → L.L.ι)
variable {σ z J} (hJ : Good L.L z J) {k : ℕ} {x x' : T ⟶ A} {g g' : Th (T' ⟶ A) (T'.left.presheaf.stalk z)ˣ}
include hJ
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace IsGeo
theorem _root_.solution (c : CubicalStr A L) (hG : GlobalFnsSt) (hA : IsAbelianScheme A) (h : IsGeo σ z J k x g) (hx : x ^ k = 1) (y) :
    g.f y = g.f 1 * cubN (cubV c z J) k 1 g.x y := by
  obtain ⟨e, K, _, φ, ε, u, hu, hF, v⟩ := h
  rw [← v, ← v, e]; exact val_theta c hG hA hx u hu hF σ y hJ
end IsGeo
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
