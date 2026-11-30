-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.fixed_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:59:23.866152+00:00
-- url     : https://prove2.me/submissions/8809e1b5-8941-4b49-8814-db0b2c48c17c

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_a9.hex_02.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_coord_tD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (T : Set (Ks ≃ₐ[LL] Ks))
    (hT : ∀ x : Ks, (∀ τ ∈ T, τ x = x) → ∃ c : LL, algebraMap LL Ks c = x)
    (y : Ks ⊗[LL] D) (hy : ∀ τ ∈ T, tD D τ y = y) : ∃ w : D, y = (1 : Ks) ⊗ₜ[LL] w := by
  classical
  obtain ⟨b⟩ : Nonempty (Module.Basis _ LL D) := ⟨Module.Basis.ofVectorSpace LL D⟩
  have hc : ∀ i, ∃ c : LL, algebraMap LL Ks c = (Algebra.TensorProduct.basis Ks b).repr y i :=
    fun i => hT _ (fun τ hτ => by rw [← coord_tD b τ y i, hy τ hτ])
  choose a ha using hc
  refine ⟨∑ i ∈ ((Algebra.TensorProduct.basis Ks b).repr y).support, a i • b i, ?_⟩
  apply (Algebra.TensorProduct.basis Ks b).repr.injective
  ext j
  rw [Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, map_sum]
  first
    | (simp only [map_smul, Module.Basis.repr_self, Finsupp.coe_finset_sum, Finset.sum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finsupp.mem_support_iff]
       split_ifs with hj
       · exact ha j
       · rw [map_zero]
         exact (not_not.mp hj).symm)
    | (simp [Finsupp.single_apply]
       split_ifs with hj
       all_goals first
         | exact ha j
         | exact (ha j).symm
         | (rw [map_zero]; simpa using hj)
         | (rw [map_zero]; exact (not_not.mp hj).symm)
         | simp_all)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
