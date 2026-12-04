-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.weyl_lattice_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:46:26.6264+00:00
-- url     : https://prove2.me/submissions/9e4a7e10-5b15-49f8-945a-45a9a48a68be

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Mathlib
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Theorems.hex_ca.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_weyl_support_row_weight_le
import Theorems.hex_44.hex_8f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_variable_le_row_weight
import Theorems.hex_15.hex_8e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bounded_monomials_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
variable {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (hν : Antitone ν) : Module.Finite ℤ (Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν) := by
  classical
  have hfin := bounded_monomials_finite (r := r) (n := n) (∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a)
  have hT : (Submodule.span ℤ ((fun d => MvPolynomial.monomial d (1 : ℤ)) ''
      {d : Fin r × Fin n →₀ ℕ | ∀ v, d v ≤ ∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a})).FG :=
    Submodule.fg_def.mpr ⟨_, hfin.image _, rfl⟩
  have hle : Formalism.GradedWeylDivisibility.weyl ℤ r n hn ν ≤ Submodule.span ℤ ((fun d => MvPolynomial.monomial d (1 : ℤ)) ''
      {d : Fin r × Fin n →₀ ℕ | ∀ v, d v ≤ ∑ a, Formalism.GradedWeylDivisibility.rowNu (r := r) ν a}) := by
    intro f hf
    rw [MvPolynomial.as_sum f]
    refine Submodule.sum_mem _ fun d hd => ?_
    have hd' : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hmono : MvPolynomial.monomial d (MvPolynomial.coeff d f) =
        MvPolynomial.coeff d f • MvPolynomial.monomial d (1 : ℤ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmono]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, ?_, rfl⟩)
    intro v
    exact (variable_le_row_weight d v).trans (weyl_support_row_weight_le ℤ hn ν hν f hf d hd' v.1)
  have hN : IsNoetherian ℤ _ := isNoetherian_of_fg_of_noetherian _ hT
  exact Module.Finite.iff_fg.mpr ((isNoetherian_submodule.mp hN) _ hle)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
