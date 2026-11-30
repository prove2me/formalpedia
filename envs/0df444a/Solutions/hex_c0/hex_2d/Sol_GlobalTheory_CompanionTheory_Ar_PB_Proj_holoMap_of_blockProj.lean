-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Proj.holoMap_of_blockProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:33:47.68+00:00
-- url     : https://prove2.me/submissions/f97952cd-dd94-4d49-a9f5-1d6bf0e38ad9

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Theorems.hex_4e.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_exists_holoMap_of_local_lifts
import Theorems.hex_eb.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_comp_mem_mcPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Proj
namespace GlobalTheory.CompanionTheory.Ar.PB.Proj
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)] (κ : K → K') (v : (Σ k, ι k) → (Σ k, ι' k)) (P : Ideal (MRing ι)) (P' J' : Ideal (MRing ι')) (D D' : ℕ) (R : AnLogRes P ⊤ D) (R' : AnLogRes P' J' D'), IsBlockMap κ v → P ≤ imageZ v P' → ∃ h : R'.X → R.X, HoloMap R'.A R.A h ∧ ∀ x, SameOrbit (R.lift (h x) (h x)) (R'.lift x x ∘ v) := by
  intro K _ ι _ K' _ ι' _ κ v P P' J' D D' R R' hb hP
  refine exists_holoMap_of_local_lifts R R'.A (V := R'.U) (μ := fun y u => R'.lift y u ∘ v)
    R'.isOpen_U R'.mem_U (fun y q => R'.holo y (v q))
    (fun y u hu => comp_mem_mcPts hb hP (R'.mem y u hu)) ?_
  intro y y' u hu
  obtain ⟨c, hc, e⟩ := R'.compat y y' u hu
  refine ⟨c ∘ κ, fun k => hc _, ?_⟩
  funext p
  have := congrFun e (v p)
  simpa [hb.2.2.1 p] using this
end GlobalTheory.CompanionTheory.Ar.PB.Proj
