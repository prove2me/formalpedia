-- Prove2me | solution 1 for Nikodym.LowerBound.mul_mem_sup_pow_idealOfVars_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:59:58.641999+00:00
-- url     : https://prove2.me/submissions/553bc79b-8017-46e0-a9c1-826d237a554f

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Theorems.hex_1f.hex_00.Thm_Nikodym_LowerBound_mem_pow_idealOfVars_of_isHomogeneous

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {I : Ideal (MvPolynomial (Fin d) K)}
    {i j : ℕ} {a F : MvPolynomial (Fin d) K} (ha : a.IsHomogeneous i)
    (hF : F ∈ I ⊔ idealOfVars (Fin d) K ^ (j + 1)) :
    a * F ∈ I ⊔ idealOfVars (Fin d) K ^ (i + j + 1) := by
  have h1 : a * F ∈ idealOfVars (Fin d) K ^ i * (I ⊔ idealOfVars (Fin d) K ^ (j + 1)) :=
    Ideal.mul_mem_mul (mem_pow_idealOfVars_of_isHomogeneous ha) hF
  refine (?_ : idealOfVars (Fin d) K ^ i * (I ⊔ idealOfVars (Fin d) K ^ (j + 1)) ≤
    I ⊔ idealOfVars (Fin d) K ^ (i + j + 1)) h1
  rw [Ideal.mul_sup, ← pow_add, add_assoc]
  exact sup_le_sup_right Ideal.mul_le_right _
end Nikodym.LowerBound
