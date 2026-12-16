-- Prove2me | solution 1 for GlobalTheory.PolFan.CarDim.Tw.qMap_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:33:28.584488+00:00
-- url     : https://prove2.me/submissions/6a3bd475-db37-4604-ab8a-fed6f91c1e4b

import Mathlib
import Definitions.hex_d2.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullLinInjective
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_16.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarrierDimInvFunHostFixingAutInvariant
import Theorems.hex_6d.hex_0d.Thm_GlobalTheory_PolFan_CarDim_Tw_qMap_mk
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
  {Y Y' : Type} [AddCommGroup Y] [Module O Y] [AddCommGroup Y'] [Module O Y'] {m : ℕ}
namespace GlobalTheory.PolFan.CarDim.Tw
theorem _root_.solution {τ : Y' ≃+ Y} (hτ : ∀ (a : O) (y : Y'), τ (a • y) = σ a • τ y) (β : LinearMap.BilinForm ℤ Y) (a : O)
    (z : Y' ⧸ orad (O := O) (pullA τ β)) : qMap hτ β (a • z) = σ a • qMap hτ β z := by
  induction z using Submodule.Quotient.induction_on with
  | H x => rw [← Submodule.Quotient.mk_smul, qMap_mk, qMap_mk, hτ, Submodule.Quotient.mk_smul]
end GlobalTheory.PolFan.CarDim.Tw
