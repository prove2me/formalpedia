-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellChar.relDeltaHalf_eq_one_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:50:08.321596+00:00
-- url     : https://prove2.me/submissions/015141c1-c08a-4371-81dc-f5ac2e8cce0a

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_c3.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RefinedBlockOrderCompat
import Theorems.hex_e5.hex_70.Thm_GlobalTheory_CompanionTheory_CellChar_valuation_det_eq_one
import Theorems.hex_44.hex_e2.Thm_GlobalTheory_SmGL_deltaHalf_apply
import Theorems.hex_13.hex_fe.Thm_GlobalTheory_SmGL_isUnram_absPow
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
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical leviPar normLeviParSqrtModular)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellChar
open ValuativeRel GroundTheory.Automorphic.GLnLocal
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β' : Type} [Fintype α] [LinearOrder α] [Fintype β'] [LinearOrder β'] {N : ℕ}
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {c : α → β' → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
namespace GlobalTheory.CompanionTheory.CellChar
theorem _root_.solution (e : (Σ i, m i) ≃ Fin N) (f : ∀ i, (Σ j, c i j) ≃ m i)
    (x : Levi k m) (hx : x ∈ relParab k f) (hint : leviEmb k e x ∈ integralGL k N) :
    relDeltaHalf k c (relProj k f ⟨x, hx⟩) = 1 := by
  obtain ⟨h1, h2⟩ := (mem_integralGL_iff k N).1 hint
  rw [relDeltaHalf_apply]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [deltaHalf_apply]
  refine Finset.prod_eq_one fun j _ => ?_
  refine isUnram_absPow k _ _ (valuation_det_eq_one _ (fun a b => ?_) fun a b => ?_)
  · have := h1 (e ⟨i, f i ⟨j, a⟩⟩) (e ⟨i, f i ⟨j, b⟩⟩)
    rw [leviEmb_apply_same] at this
    exact this
  · have := h2 (e ⟨i, f i ⟨j, a⟩⟩) (e ⟨i, f i ⟨j, b⟩⟩)
    rw [← map_inv, leviEmb_apply_same] at this
    have e1 : ((relProj k f ⟨x, hx⟩ i j)⁻¹ : GL (c i j) k) = relProj k f (⟨x, hx⟩⁻¹) i j := by
      rw [map_inv]
      rfl
    rw [e1]
    exact this
end GlobalTheory.CompanionTheory.CellChar
