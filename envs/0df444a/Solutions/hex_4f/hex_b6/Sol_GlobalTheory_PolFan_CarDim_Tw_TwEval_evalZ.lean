-- Prove2me | solution 1 for GlobalTheory.PolFan.CarDim.Tw.TwEval.evalZ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:20:26.291943+00:00
-- url     : https://prove2.me/submissions/54dddaf4-10a6-49a7-88e6-536d276dfde0

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_16.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimInvFunHostFixingAutInvariant
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.CarDim
open GlobalTheory.PolFan.CarDim.Tw
variable {O : Type} [CommRing O] {bar : O → O} {σ : O ≃+* O} {ψ : InvFun O}
  {Y Y' : Type} [AddCommGroup Y] [Module O Y] [AddCommGroup Y'] [Module O Y']
namespace GlobalTheory.PolFan.CarDim.Tw
namespace TwEval
theorem _root_.solution (h : TwEval σ ψ) [Module.Finite O Y] [Module.Finite O Y'] {τ : Y' ≃+ Y}
    (hτ : ∀ (a : O) (y : Y'), τ (a • y) = σ a • τ y) (β : LinearMap.BilinForm ℤ Y) :
    ψ.evalZ (pullA τ β) = ψ.evalZ β :=
  h Y Y' τ hτ fun a b => (β a b : ℝ)
end TwEval
end GlobalTheory.PolFan.CarDim.Tw
