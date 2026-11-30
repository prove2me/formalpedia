-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellChar.relDeltaHalf_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:36:38.487546+00:00
-- url     : https://prove2.me/submissions/f418c892-00a3-48e9-84b8-820ab2527395

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_c3.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RefinedBlockOrderCompat
import Theorems.hex_ff.hex_3f.Thm_GlobalTheory_CompanionTheory_CellChar_nabs_det_diag
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a6.hex_3d.Thm_GlobalTheory_SmGL_modulus_pos
import Theorems.hex_13.hex_c3.Thm_GlobalTheory_SmGL_relDeltaHalf_apply
import Theorems.hex_0f.hex_91.Thm_GlobalTheory_SmGL_val_deltaHalf
import Theorems.hex_9e.hex_d3.Thm_GroundTheory_LocalField_modulus_pos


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
    (x : Levi k m) (hx : x ∈ relParab k f) (μ : Fin N → ℤ)
    (hd : leviEmb k e x = GroundTheory.Automorphic.Cartan.diagPow k N μ) :
    ((relDeltaHalf k c (relProj k f ⟨x, hx⟩) : ℂˣ) : ℂ) =
      ((√(∏ i, ∏ j, (∏ t : c i j, ((GroundTheory.Automorphic.Measures.modulus
        ((uniformizer k : k) ^ μ (e ⟨i, f i ⟨j, t⟩⟩)) : NNReal) : ℝ)) ^ modExp (c i) j) : ℝ) : ℂ) := by
  have h1 : ∀ i, GlobalTheory.SmGL.modulus k (c i) (relProj k f ⟨x, hx⟩ i) =
      ∏ j, (∏ t : c i j, ((GroundTheory.Automorphic.Measures.modulus
        ((uniformizer k : k) ^ μ (e ⟨i, f i ⟨j, t⟩⟩)) : NNReal) : ℝ)) ^ modExp (c i) j := fun i => by
    rw [GlobalTheory.SmGL.modulus]
    exact Finset.prod_congr rfl fun j _ => by rw [nabs_det_diag k e f x hx μ hd i j]
  simp_rw [← h1]
  rw [relDeltaHalf_apply, Units.coe_prod,
    Real.sqrt_prod _ fun i _ => (GlobalTheory.SmGL.modulus_pos k _).le, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ => val_deltaHalf k _
end GlobalTheory.CompanionTheory.CellChar
