-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Trees.tensOp_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T10:18:42.778578+00:00
-- url     : https://prove2.me/submissions/a5d01ac3-2cb0-4f8c-bf52-650d0bdeaa2a

import Definitions.hex_05.hex_d9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TrStable
import Definitions.hex_37.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TensorOperatorTrees_TensOpMaps
import Theorems.hex_39.hex_cc.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_A_sum_mem
import Theorems.hex_ce.hex_08.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_tensOp_sum
import Theorems.hex_2b.hex_54.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_tensor_pair_finite_sum
import Theorems.hex_31.hex_44.Thm_PositivityTheory_Rg_Rs_ParabolicProjection_tensor_pair_finite_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
open PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.Rs.InducedTensorMap.Main PositivityTheory.Rg.Rs.ParabolicProjection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r s : ℕ}
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
theorem _root_.solution {U₁ U₁' : Submodule ℂ (Sm E r)} {U₂ U₂' : Submodule ℂ (Sm E s)} {g₁ : Sm E r →ₗ[ℂ] Sm E r}
    {g₂ : Sm E s →ₗ[ℂ] Sm E s} (hm₁ : ∀ ψ ∈ U₁, g₁ ψ ∈ U₁') (hm₂ : ∀ ψ ∈ U₂, g₂ ψ ∈ U₂')
    {F : GA E r × GA E s → ℂ} (hF : F ∈ tens2 U₁ U₂) : tensOp g₁ g₂ F ∈ tens2 U₁' U₂' := by
  obtain ⟨n, ψ₁, ψ₂, u₁, u₂, rfl⟩ := InducedTensorMap.tensor_pair_finite_sum hF
  rw [tensOp_sum]
  exact InducedTensorMap.A.sum_mem (fun i => hm₁ _ (u₁ i)) fun i => hm₂ _ (u₂ i)
end PositivityTheory.Rg.BcB.SpectralAccumulation.Trees
