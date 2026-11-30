-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellOff.cell_antidiag_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:06:30.280205+00:00
-- url     : https://prove2.me/submissions/29aa3048-c4c5-43e7-9417-8e222b3d3bee

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_24.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorScalarUniformizer
import Definitions.hex_ee.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralExponentBoundOver
import Definitions.hex_e3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellFunctorNonscalarOffdiag
import Theorems.hex_85.hex_aa.Thm_GlobalTheory_CompanionTheory_CellOff_intertwining_zero_of_top
import Theorems.hex_da.hex_50.Thm_GlobalTheory_CompanionTheory_CellOff_twoChar_apply
import Theorems.hex_c0.hex_93.Thm_GlobalTheory_CompanionTheory_CellOff_mem_relParab_of_antidiag
import Theorems.hex_7d.hex_92.Thm_GlobalTheory_CompanionTheory_CellOff_cellChar_antidiag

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
    (B : SizeMatrix (Two (Fin a) (Fin b)) (Two (Fin a) (Fin b)))
    (f : ∀ i, (Σ j, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) i)
    (g : ∀ j, (Σ i, Fin (B.1 i j)) ≃ Two (Fin a) (Fin b) j)
    (h₀ : B.1 false false = 0) (h₁ : B.1 true true = 0) (y : GL (Fin a) k)
    (hy : χ₁ (GeneralLinearGroup.det y) ≠ χ₂ (GeneralLinearGroup.det y))
    (ρ : Representation ℂ (Levi k (Two (Fin a) (Fin b))) W)
    (hρ : ∀ y v, ρ y v = ((twoChar χ₁ χ₂ (Fin a) (Fin b) y : ℂˣ) : ℂ) • v)
    (φ : (cellFunctor f g ρ).IntertwiningMap ρ) : φ.toLinearMap = 0 := by
  have hP : ∀ z, z ∈ relParab k g := mem_relParab_of_antidiag B g h₀ h₁
  refine intertwining_zero_of_top f g ρ (twoChar χ₁ χ₂ (Fin a) (Fin b)) hρ φ hP
    (GlobalTheory.SmGL.leviTwo k (Fin a) (Fin b) (y, 1)) _ (hρ _) ?_
  rw [cellChar_antidiag B f g h₀ h₁ χ₁ χ₂ _ (hP _), twoChar_apply]
  show ((χ₁ (GeneralLinearGroup.det (1 : GL (Fin b) k)) * χ₂ (GeneralLinearGroup.det y) : ℂˣ) : ℂ) ≠
    ((χ₁ (GeneralLinearGroup.det y) * χ₂ (GeneralLinearGroup.det (1 : GL (Fin b) k)) : ℂˣ) : ℂ)
  rw [map_one, map_one, map_one, one_mul, mul_one]
  exact fun h => hy (Units.ext h).symm
end GlobalTheory.CompanionTheory.CellOff
