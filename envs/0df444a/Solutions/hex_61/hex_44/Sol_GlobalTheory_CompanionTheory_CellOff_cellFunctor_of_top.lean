-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.cellFunctor_of_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:40:37.417269+00:00
-- url     : https://prove2.me/submissions/8dc744d6-6ba8-4145-9970-58d6f2e4591f

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Theorems.hex_de.hex_0d.Thm_GlobalTheory_CompanionTheory_CellOff_cellFunctor_law
import Theorems.hex_65.hex_43.Thm_GlobalTheory_CompanionTheory_CellOff_cellChar_conj
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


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
theorem _root_.solution (f : ∀ i, (Σ j, c i j) ≃ m i) (g : ∀ j, (Σ i, c i j) ≃ m' j)
    (ρ : Representation ℂ (Levi k m) W) (χ' : Levi k m →* ℂˣ)
    (hρ : ∀ y v, ρ y v = ((χ' y : ℂˣ) : ℂ) • v) (hP : ∀ x, x ∈ relParab k g) (x : Levi k m')
    (w : smoothPart (ind (relParab k g) ((twist ((relJac f ρ).comp (swapBlocks k c))
      (relDeltaHalf k fun j i => c i j)).comp (relProj k g)))) :
    cellFunctor f g ρ x w = ((cellChar f g χ' ⟨x, hP x⟩ : ℂˣ) : ℂ) • w := by
  apply Subtype.ext
  apply Subtype.ext
  funext y
  have hp : y * x * y⁻¹ ∈ relParab k g := hP _
  have hyx : y * x = (y * x * y⁻¹) * y := by group
  have hc : cellChar f g χ' ⟨y * x * y⁻¹, hp⟩ = cellChar f g χ' ⟨x, hP x⟩ :=
    cellChar_conj f g χ' ⟨x, hP x⟩ ⟨y, hP y⟩
  show w.1.1 (y * x) = ((cellChar f g χ' ⟨x, hP x⟩ : ℂˣ) : ℂ) • w.1.1 y
  rw [hyx, ← hc]
  exact cellFunctor_law f g ρ χ' hρ ⟨y * x * y⁻¹, hp⟩ y w
end GlobalTheory.CompanionTheory.CellOff
