-- Prove2me | solution 1 for GlobalTheory.T.mem_prodSpan_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:56.673473+00:00
-- url     : https://prove2.me/submissions/6c5d818b-0703-4717-9c4a-283731a9ef6a

import Mathlib
import Definitions.hex_c4.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInf
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_eb.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdSpanInfStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_83.hex_5e.Thm_GlobalTheory_CompanionTheory_LimV_Slices_mem_prodSpan_inf_of_slices
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A B : Type} (U₁ S₁ : Submodule ℂ (A → ℂ)) (U₂ S₂ : Submodule ℂ (B → ℂ)) (G : A × B → ℂ), G ∈ prodSpan U₁ U₂ → (∀ y, (fun x => G (x, y)) ∈ S₁) → (∀ x, (fun y => G (x, y)) ∈ S₂) → G ∈ prodSpan (U₁ ⊓ S₁) (U₂ ⊓ S₂) := by
  first | exact @GlobalTheory.CompanionTheory.LimV.Slices.mem_prodSpan_inf_of_slices | exact GlobalTheory.CompanionTheory.LimV.Slices.mem_prodSpan_inf_of_slices | (intros; apply GlobalTheory.CompanionTheory.LimV.Slices.mem_prodSpan_inf_of_slices <;> assumption)
end _root_.GlobalTheory.T
