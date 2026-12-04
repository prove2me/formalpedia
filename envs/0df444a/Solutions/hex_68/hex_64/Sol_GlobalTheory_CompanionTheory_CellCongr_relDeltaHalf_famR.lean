-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellCongr.relDeltaHalf_famR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:07:59.787984+00:00
-- url     : https://prove2.me/submissions/8c2ff96c-78d8-4b76-b89c-26759bb4c6e6

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_fe.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSphericalTwistOfJacquetConstituentEmptyBlock
import Definitions.hex_5e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellLeviTensorDecomposition
import Theorems.hex_0b.hex_9a.Thm_GlobalTheory_CompanionTheory_CellCongr_deltaHalf_levR
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_SmGL_relDeltaHalf_apply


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
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.EmptyFirstBlock
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellCongr
open Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c c' : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  [∀ i j, Fintype (c' i j)] [∀ i j, DecidableEq (c' i j)]
variable (f : ∀ i, (Σ j, c i j) ≃ m i) (f' : ∀ i, (Σ j, c' i j) ≃ m i) (h : ∀ i j, c i j ≃ c' i j)
omit [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
namespace GlobalTheory.CompanionTheory.CellCongr
theorem _root_.solution (h : ∀ i j, c i j ≃ c' i j) (g : ∀ i, Levi k (c i)) :
    relDeltaHalf k c' (famR k h g) = relDeltaHalf k c g := by
  rw [relDeltaHalf_apply, relDeltaHalf_apply]
  exact Finset.prod_congr rfl fun i _ => deltaHalf_levR (h i) (g i)
end GlobalTheory.CompanionTheory.CellCongr
