-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtf_frBor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:07:35.035825+00:00
-- url     : https://prove2.me/submissions/055dac4a-34ec-43c0-9c33-725bc5c9d189

import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Definitions.hex_ff.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPf
import Theorems.hex_ec.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtf_id_appLE
import Theorems.hex_54.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_isComb_iff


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {R : Type} [CommRing R] [Algebra c.F R]
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hA : TanAddSt Xo) (z : FrPt Xo c R) (t₀ : Ix Dw → Rˣ)
    (M : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) R)
    (hd : ∀ τ i, M τ i i = t₀ (some ⟨τ, i⟩)) (hlow : ∀ τ i j, i < j → M τ i j = 0) :
    FrBor t₀ z (wtf_borPt hA z t₀ M hd hlow) := by
  refine ⟨rfl, fun τ i => ⟨M τ i, hd τ i, hlow τ i, ?_⟩, 𝟙 _, Category.id_comp _, Category.id_comp _,
    fun i h => ?_⟩
  · exact (wtfA_isComb_iff z.x (z.u τ) (z.tan τ) (M τ i) _).2 rfl
  · exact wtf_id_appLE _ h _
end ReciprocityTheory.ChartRestriction.G.PullbackSections
