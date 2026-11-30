-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.cell_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:39.915611+00:00
-- url     : https://prove2.me/submissions/40cb11b6-c802-4fff-beba-fd7f01f39a81

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Theorems.hex_af.hex_2a.Thm_GlobalTheory_CompanionTheory_CellOff_sizes
import Theorems.hex_54.hex_b9.Thm_GlobalTheory_CompanionTheory_CellOff_cell_scalar_case
import Theorems.hex_89.hex_42.Thm_GlobalTheory_CompanionTheory_CellOff_cell_antidiag_case
import Theorems.hex_0a.hex_a3.Thm_GlobalTheory_CompanionTheory_CellOff_exists_sep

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
variable {a b : ℕ}
namespace GlobalTheory.CompanionTheory.CellOff
theorem _root_.solution {W : Type} [AddCommGroup W] [Module ℂ W] (χ₁ χ₂ : kˣ →* ℂˣ)
    (u₁ : IsUnitaryChar χ₁) (u₂ : IsUnitaryChar χ₂) (hne : a ≠ b ∨ χ₁ ≠ χ₂)
    (B : SizeMatrix (Two (Fin a) (Fin b)) (Two (Fin a) (Fin b)))
    (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) i)
    (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) j)
    (hc : B.1 false true ≠ 0) (s : kˣ) (hs : GlobalTheory.SplitWeil.nabs k s < 1)
    (ρ : Representation ℂ (Levi k (Two (Fin a) (Fin b))) W)
    (hρ : ∀ y v, ρ y v = ((twoChar χ₁ χ₂ (Fin a) (Fin b) y : ℂˣ) : ℂ) • v)
    (φ : (cellFunctor f g ρ).IntertwiningMap ρ) : φ.toLinearMap = 0 := by
  by_cases hz : B.1 false false + B.1 true true = 0
  · have h0 : B.1 false false = 0 := by omega
    have h1 : B.1 true true = 0 := by omega
    obtain ⟨e1, e2, e3, e4⟩ := sizes B
    have hab : a = b := by omega
    have ha : 0 < a := by omega
    have hχ : χ₁ ≠ χ₂ := hne.resolve_left (fun h => h hab)
    obtain ⟨y, hy⟩ := exists_sep ha hχ
    exact cell_antidiag_case χ₁ χ₂ B f g h0 h1 y hy ρ hρ φ
  · exact cell_scalar_case χ₁ χ₂ u₁ u₂ B f g hc hz s hs ρ hρ φ
end GlobalTheory.CompanionTheory.CellOff
