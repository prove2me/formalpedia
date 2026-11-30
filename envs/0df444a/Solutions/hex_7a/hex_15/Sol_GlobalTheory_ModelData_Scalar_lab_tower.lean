-- Prove2me | solution 1 for GlobalTheory.ModelData.Scalar.lab_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:37:54.502133+00:00
-- url     : https://prove2.me/submissions/e21b1dd7-a4f3-4614-a8bb-e5d6ae2d05fb

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_59.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationSeriesTermsNestStatement
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantTermRepresentativeDependenceStatement
import Definitions.hex_ff.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionLabelSystemsSeriesScalarIndependentOfLeve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.ModelData GlobalTheory.ModelData.Scalar
variable {O : Type} [CommRing O] {N : NumD O} {La : Type} [AddCommGroup La] {EF : LinearMap.BilinForm ℤ La}
  {ζ : ℕ → Oˣ} {lab : ∀ k : ℕ, La → N.QT k}
namespace GlobalTheory.ModelData.Scalar
theorem _root_.solution (h : Labels N EF ζ lab) {k m K : ℕ} (hk : 0 < k) (hm : 0 < m) (hK : K = k * m) (a : La)
    (p : N.QT k) (h1 : p.1.1 = (lab K a).1.1) (h2 : p.1.2 = (lab K a).1.2 ^ m) : N.QEq p (lab k a) := by
  subst hK
  exact h.2.2.2.1 k m hk hm a p h1 h2
end GlobalTheory.ModelData.Scalar
