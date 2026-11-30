-- Prove2me | solution 1 for GlobalTheory.FockAdj.fock_adjoint_orthogonal_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:13:46.79862+00:00
-- url     : https://prove2.me/submissions/cec05a3a-2c06-4182-b916-038c11617e88

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_01.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjointOrthogonalInjective
import Theorems.hex_2d.hex_0d.Thm_GlobalTheory_FockAdj_inner_eq_zero_of_isHomogeneous
import Theorems.hex_87.hex_e3.Thm_GlobalTheory_FockAdj_injective_of_isFockIP
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_FockDeg_inner_X_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAdj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
variable {σ : Type} [DecidableEq σ] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
namespace GlobalTheory.FockAdj
theorem _root_.solution :
    ∀ (σ : Type) [DecidableEq σ] (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (ι : MvPolynomial σ ℂ →ₗ[ℂ] H), IsFockIP ι →
      (∀ (i : σ) (P Q : MvPolynomial σ ℂ),
        inner ℂ (ι (X i * P)) (ι Q) = inner ℂ (ι P) (ι (pderiv i Q))) ∧
      (∀ (d e : ℕ) (P Q : MvPolynomial σ ℂ), d ≠ e → P ∈ homog σ d → Q ∈ homog σ e →
        inner ℂ (ι P) (ι Q) = 0) ∧ Function.Injective ι :=
  fun _ _ _ _ _ _ hι => ⟨GlobalTheory.FockDeg.inner_X_mul hι,
    fun _ _ _ _ hde hP hQ => inner_eq_zero_of_isHomogeneous hι hde hP hQ,
    injective_of_isFockIP hι⟩
end GlobalTheory.FockAdj
