-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.mem_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:10:51.327893+00:00
-- url     : https://prove2.me/submissions/3668e66c-e250-4e57-9745-2453ae417559

import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt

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
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {M : LB Y} (s : LB.Sec M) (y : Y) :
    y ∈ nonzeroLocus s ↔ ∃ k, y ∈ M.U k ∧ IsUnit (gs (𝟙 Y) y _ (s.f k)) := by
  simp only [nonzeroLocus, TopologicalSpace.Opens.mem_iSup]
  refine exists_congr fun k => ?_
  constructor
  · intro hy
    have hk : y ∈ M.U k := Scheme.basicOpen_le _ _ hy
    refine ⟨hk, ?_⟩
    have hu := (Scheme.mem_basicOpen Y (s.f k) y hk).1 hy
    unfold gs
    rw [dif_pos (show (𝟙 Y : Y ⟶ Y) y ∈ M.U k by simpa using hk)]
    exact hu
  · rintro ⟨hk, hu⟩
    unfold gs at hu
    rw [dif_pos (show (𝟙 Y : Y ⟶ Y) y ∈ M.U k by simpa using hk)] at hu
    exact (Scheme.mem_basicOpen Y (s.f k) y hk).2 hu
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
