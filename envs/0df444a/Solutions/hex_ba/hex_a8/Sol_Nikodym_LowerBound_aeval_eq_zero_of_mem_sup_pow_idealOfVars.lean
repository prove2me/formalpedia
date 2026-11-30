-- Prove2me | solution 1 for Nikodym.LowerBound.aeval_eq_zero_of_mem_sup_pow_idealOfVars
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:49:29.881782+00:00
-- url     : https://prove2.me/submissions/061b68cb-235e-4c85-b35f-24e814f549b8

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Theorems.hex_81.hex_64.Thm_Nikodym_LowerBound_homogeneousComponent_eq_zero_of_aeval_mem_sup_pow_idealOfVars

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}
namespace Nikodym.LowerBound
theorem _root_.solution (hy : ∀ i, (y i).IsHomogeneous 1)
    (hinj : Function.Injective
      (aeval (fun i ↦ Ideal.Quotient.mk (tangentIdeal I) (y i)) :
        MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin d) K ⧸ tangentIdeal I))
    {r : ℕ} {G : MvPolynomial (Fin s) K} (hG : G.totalDegree < r)
    (h : aeval y G ∈ I ⊔ idealOfVars (Fin d) K ^ r) : G = 0 := by
  rw [← sum_homogeneousComponent G]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  exact homogeneousComponent_eq_zero_of_aeval_mem_sup_pow_idealOfVars hy hinj hG h r n (by omega)
end Nikodym.LowerBound
