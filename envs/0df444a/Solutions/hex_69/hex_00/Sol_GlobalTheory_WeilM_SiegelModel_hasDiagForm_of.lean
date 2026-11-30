-- Prove2me | solution 1 for GlobalTheory.WeilM.SiegelModel.hasDiagForm_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:55.090749+00:00
-- url     : https://prove2.me/submissions/4515199b-c1dc-46a5-a50d-6cd5860dd4e9

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix ValuativeRel NumberField
open scoped NNReal Topology
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SiegelModel
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
omit [Invertible (2 : R)]
namespace GlobalTheory.WeilM.SiegelModel
theorem _root_.solution (C : TestClass R) (S : Submodule ℂ ((κ → R) → ℂ)) (m : S →ₗ[ℂ] ℂ)
    (hS : ∀ φ ∈ C.sp (κ ⊕ κ), (fun u => φ (Sum.elim u u)) ∈ S)
    (hT : ∀ (f : S) (a : κ → R), ∃ h : (fun u => f.1 (u + a)) ∈ S, m ⟨_, h⟩ = m f)
    (h0 : ∃ φ, ∃ h : φ ∈ C.sp (κ ⊕ κ), m ⟨_, hS φ h⟩ ≠ 0)
    (hadm : ∀ l : ((κ ⊕ κ → R) → ℂ) →ₗ[ℂ] ℂ, (∀ φ (h : φ ∈ C.sp (κ ⊕ κ)), l φ = m ⟨_, hS φ h⟩) → l ∈ C.adm (κ ⊕ κ)) :
    HasDiagForm C κ := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend m
  have hg' : ∀ f (h : f ∈ S), g f = m ⟨f, h⟩ := fun f h => LinearMap.congr_fun hg ⟨f, h⟩
  let l := g ∘ₗ LinearMap.funLeft ℂ ℂ fun u : κ → R => (Sum.elim u u : κ ⊕ κ → R)
  have hl : ∀ φ (h : φ ∈ C.sp (κ ⊕ κ)), l φ = m ⟨_, hS φ h⟩ := fun φ h => hg' _ _
  obtain ⟨φ₀, h₀, h₁⟩ := h0
  refine ⟨l, hadm l hl, ⟨φ₀, h₀, by rwa [hl _ h₀]⟩, fun φ hφ φ' a h => ?_⟩
  obtain ⟨h1, h2⟩ := hT ⟨_, hS φ hφ⟩ a
  rw [hl φ hφ, ← h2, ← hg']
  exact congrArg g (funext h)
end GlobalTheory.WeilM.SiegelModel
