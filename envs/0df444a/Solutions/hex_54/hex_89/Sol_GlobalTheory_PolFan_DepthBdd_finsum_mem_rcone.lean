-- Prove2me | solution 1 for GlobalTheory.PolFan.DepthBdd.finsum_mem_rcone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:23:16.907636+00:00
-- url     : https://prove2.me/submissions/606ad743-0865-432c-b0e8-79a73f555ed2

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_a7.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthSetBddAboveOfUniqueCentre
import Theorems.hex_01.hex_a3.Thm_GlobalTheory_PolFan_DepthBdd_zero_mem_rcone
import Theorems.hex_1a.hex_ea.Thm_GlobalTheory_PolFan_DepthBdd_add_mem_rcone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan
open GlobalTheory.PolFan.DepthBdd
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m m' : ℕ}
namespace GlobalTheory.PolFan.DepthBdd
theorem _root_.solution {u : Fin m → LinearMap.BilinForm ℤ X} {ι : Type} (s : Finset ι)
    (f : ι → X →ₗ[ℤ] X →ₗ[ℤ] ℝ) (h : ∀ i ∈ s, f i ∈ rcone u) : ∑ i ∈ s, f i ∈ rcone u :=
  Finset.sum_induction f (· ∈ rcone u) (fun _ _ => add_mem_rcone) (zero_mem_rcone u) h
end GlobalTheory.PolFan.DepthBdd
