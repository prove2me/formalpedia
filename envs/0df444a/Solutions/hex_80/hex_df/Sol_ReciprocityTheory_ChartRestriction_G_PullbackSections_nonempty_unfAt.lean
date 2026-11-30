-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.nonempty_unfAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:32:13.415835+00:00
-- url     : https://prove2.me/submissions/cdab3e98-a72b-4b2e-97b8-32baa6bbd920

import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
  ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {σ : c.F →+* ℂ} {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution {U : Unf Xo c σ r} (h : IsUnf U) (k : U.Comp) (x : (U.X k).dom) :
    Nonempty (UnfAt U k x) := by
  obtain ⟨_, _, _, _, _, g, e, F, ik, φ, hiso, hpt⟩ := h
  obtain ⟨Pm, h1, h2, h3, h4, h5⟩ := hpt k x
  exact ⟨⟨g, e, F, ik, φ, hiso, Pm, h1, h2, h3, h4, h5⟩⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections
