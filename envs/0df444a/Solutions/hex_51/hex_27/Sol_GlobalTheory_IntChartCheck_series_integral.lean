-- Prove2me | solution 1 for GlobalTheory.IntChartCheck.series_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:08:18.484903+00:00
-- url     : https://prove2.me/submissions/5e2f80ab-2545-4fa7-a75a-4e3a16fd012a

import Mathlib
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_63.hex_60.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FlatGenInjective
import Theorems.hex_e6.hex_82.Thm_GlobalTheory_IntChartCheck_isIntPS_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntChartCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {T : CDVR} {io : c.F →+* T.Fr} {y : IntFr Xo c T io}
namespace GlobalTheory.IntChartCheck
theorem _root_.solution (C : IntegralChartA3 Xo c T io y) :
    letI := io.toAlgebra
    (∀ j, IsIntPS T (C.ch.B.G.F j)) ∧ (∀ a j, IsIntPS T (C.ch.B.A.act a j)) ∧ IsIntPS T C.ch.B.ph1 ∧
      IsIntPS T C.ch.B.ph2 ∧ IsIntPS T C.ch.B.sy ∧ ∀ a, IsIntPS T (C.ch.B.ad a) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, -⟩, -⟩ := C.gen
  exact ⟨fun j => (isIntPS_iff T _).2 ⟨_, h1 j⟩, fun a j => (isIntPS_iff T _).2 ⟨_, h2 a j⟩,
    (isIntPS_iff T _).2 ⟨_, h3⟩, (isIntPS_iff T _).2 ⟨_, h4⟩, (isIntPS_iff T _).2 ⟨_, h5⟩,
    fun a => (isIntPS_iff T _).2 ⟨_, h6 a⟩⟩
end GlobalTheory.IntChartCheck
