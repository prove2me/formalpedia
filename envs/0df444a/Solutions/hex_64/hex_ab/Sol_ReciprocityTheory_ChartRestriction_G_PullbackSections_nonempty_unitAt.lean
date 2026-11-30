-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.nonempty_unitAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:32:16.919778+00:00
-- url     : https://prove2.me/submissions/0f8f08e5-42cb-4adb-a44e-0fe858742f5c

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
theorem _root_.solution {U : Unf Xo c σ r} {k : U.Comp} {x : (U.X k).dom} (W : UnfAt U k x)
    (hu : ∀ τ' i', ‖dmin (U.X k).Gm x.1 τ' i'‖ = 1) : Nonempty (UnitAt W) := by
  obtain ⟨Hm, χl, fr, θ, Fd, h0, h0', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := W.unit hu
  exact ⟨⟨Hm, χl, fr, θ, Fd, h0, h0', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
end ReciprocityTheory.ChartRestriction.G.PullbackSections
