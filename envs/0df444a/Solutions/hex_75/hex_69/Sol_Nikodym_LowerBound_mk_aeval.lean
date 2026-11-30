-- Prove2me | solution 1 for Nikodym.LowerBound.mk_aeval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:54:45.697789+00:00
-- url     : https://prove2.me/submissions/20481425-5c1e-464c-b3f1-5e92ef2893eb

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal (MvPolynomial (Fin d) K)) (y : Fin s → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin s) K) :
    Ideal.Quotient.mk J (aeval y G) = aeval (fun i ↦ Ideal.Quotient.mk J (y i)) G := by
  rw [← Ideal.Quotient.mkₐ_eq_mk K, ← comp_aeval]
  rfl
end Nikodym.LowerBound
