-- Prove2me | solution 1 for GlobalTheory.RootEx.LatOpen.isOpen_of_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:41:24.518371+00:00
-- url     : https://prove2.me/submissions/605cfd16-6d1f-4034-a2e2-f0ccf3beeea4

import Mathlib
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
import Definitions.hex_64.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenAndRelIndexNeZero
import Theorems.hex_48.hex_56.Thm_GlobalTheory_RootEx_LatOpen_eventually_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms GlobalTheory.RootEx.UnfoldShape
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.LatOpen
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type}
namespace GlobalTheory.RootEx.LatOpen
theorem _root_.solution [Fintype ι] [DecidableEq ι] (L : Submodule 𝒪[k] (ι → k))
    (hL : Submodule.span k (L : Set (ι → k)) = ⊤) : IsOpen (L : Set (ι → k)) := by
  refine AddSubgroup.isOpen_of_mem_nhds L.toAddSubgroup (g := 0) ?_
  have h : ∀ᶠ x in nhds (0 : ι → k), ∀ i, x i • (Pi.single i (1 : k) : ι → k) ∈ L := by
    refine Filter.eventually_all.2 fun i => ?_
    have ht : Filter.Tendsto (fun x : ι → k => x i) (nhds 0) (nhds 0) :=
      (continuous_apply i).tendsto (0 : ι → k)
    exact ht.eventually (eventually_smul_mem L hL _)
  filter_upwards [h] with x hx
  have e : x = ∑ i, x i • (Pi.single i (1 : k) : ι → k) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  change x ∈ L
  rw [e]
  exact L.sum_mem fun i _ => hx i
end GlobalTheory.RootEx.LatOpen
