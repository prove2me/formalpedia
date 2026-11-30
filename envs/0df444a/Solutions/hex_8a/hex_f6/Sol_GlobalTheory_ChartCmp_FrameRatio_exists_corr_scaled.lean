-- Prove2me | solution 1 for GlobalTheory.ChartCmp.FrameRatio.exists_corr_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T02:38:02.900096+00:00
-- url     : https://prove2.me/submissions/453c72f2-3385-43d6-9ce7-217e9dfe0e01

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_e8.hex_a0.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqA
import Definitions.hex_3c.hex_e3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqB
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Theorems.hex_62.hex_b6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GaugeR_ratio_of_gen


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open Formalism.MainNotions.ModuliIntegralCharts.H1
open GlobalTheory GlobalTheory.ChartCmp GlobalTheory.ChartCmp.FrameRatio
namespace GlobalTheory.ChartCmp.FrameRatio
theorem _root_.solution {X Y : Scheme.{0}} (L : LB X) (hL : L.IsLB) {K : Type} [Fintype K]
    (φ φ' : K → (Y ⟶ X)) (h : φ = φ') (ε : K → ℤ) (g : LB.Gen (LB.LinComb L φ ε))
    (g' : LB.Gen (LB.LinComb L φ' ε)) (hg : g.IsGen) (hg' : g'.IsGen) :
    ∃ U : Γ(Y, ⊤)ˣ, LB.Gen.Corr L φ ε φ' ε g
      (⟨fun j => res le_top U * g'.s j⟩ : LB.Gen (LB.LinComb L φ' ε)) := by
  subst h
  obtain ⟨U, hU⟩ := GaugeR.ratio_of_gen L hL φ ε g' g hg' hg
  refine ⟨U, fun j j' _ _ hx => ?_⟩
  obtain rfl : j = j' := funext fun k => hx k k rfl
  rw [hU j]
end GlobalTheory.ChartCmp.FrameRatio
