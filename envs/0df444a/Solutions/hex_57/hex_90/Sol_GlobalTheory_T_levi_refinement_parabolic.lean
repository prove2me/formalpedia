-- Prove2me | solution 1 for GlobalTheory.T.levi_refinement_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:48:04.045363+00:00
-- url     : https://prove2.me/submissions/6bcd4ce1-f0da-4137-90c3-a08d80fe8e94

import Mathlib
import Definitions.hex_5f.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRefinementParabolic
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_a9.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRefinementParabolicStatement
import Theorems.hex_cd.hex_55.Thm_GlobalTheory_CompanionTheory_RelUnipBridge_mem_relUnip_iff_leviEmb_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical leviPar normLeviParSqrtModular)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {α β' : Type} [Fintype α] [LinearOrder α] [Fintype β'] [LinearOrder β'] {N : ℕ} {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {c : α → β' → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)] (e : (Σ i, m i) ≃ Fin N) (f : ∀ i, (Σ j, c i j) ≃ m i) (δ : Fin N → ℕ) (hδ : ∀ i j j' (t : c i j) (t' : c i j'), δ (e ⟨i, f i ⟨j, t⟩⟩) < δ (e ⟨i, f i ⟨j', t'⟩⟩) ↔ j < j') (x : Levi k m), x ∈ relUnip k f ↔ leviEmb k e x ∈ unipotentRadical k N δ := by
  first | exact @GlobalTheory.CompanionTheory.RelUnipBridge.mem_relUnip_iff_leviEmb_mem | exact GlobalTheory.CompanionTheory.RelUnipBridge.mem_relUnip_iff_leviEmb_mem | (intros; apply GlobalTheory.CompanionTheory.RelUnipBridge.mem_relUnip_iff_leviEmb_mem <;> assumption)
end _root_.GlobalTheory.T
