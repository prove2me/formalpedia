-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.intertwining_zero_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:51:07.651566+00:00
-- url     : https://prove2.me/submissions/0d744598-d6d8-477c-bed4-a775ca2b9dda

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Theorems.hex_c2.hex_42.Thm_GlobalTheory_CompanionTheory_CellOff_intertwining_eq_zero
import Theorems.hex_61.hex_44.Thm_GlobalTheory_CompanionTheory_CellOff_cellFunctor_of_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix GlobalTheory.CellScalarTwo
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellOff
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α β : Type} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
  {m : α → Type} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {m' : β → Type} [∀ j, Fintype (m' j)] [∀ j, DecidableEq (m' j)]
  {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
  {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.CellOff
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : ∀ i, (Σ j, c i j) ≃ m i) (g : ∀ j, (Σ i, c i j) ≃ m' j)
    (ρ : Representation ℂ (Levi k m) W) (χ' : Levi k m →* ℂˣ)
    (hρ : ∀ y v, ρ y v = ((χ' y : ℂˣ) : ℂ) • v) {σ : Representation ℂ (Levi k m') V}
    (φ : (cellFunctor f g ρ).IntertwiningMap σ) (hP : ∀ x, x ∈ relParab k g)
    (x : Levi k m') (l : ℂ) (hσ : ∀ t, σ x t = l • t)
    (hne : ((cellChar f g χ' ⟨x, hP x⟩ : ℂˣ) : ℂ) ≠ l) : φ.toLinearMap = 0 := by
  exact intertwining_eq_zero φ x _ l (fun w => cellFunctor_of_top f g ρ χ' hρ hP x w) hσ hne
end GlobalTheory.CompanionTheory.CellOff
