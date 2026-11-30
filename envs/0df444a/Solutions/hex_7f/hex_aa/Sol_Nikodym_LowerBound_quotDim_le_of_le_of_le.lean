-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_le_of_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:28:08.112757+00:00
-- url     : https://prove2.me/submissions/7ea4caa8-aed8-439d-8d75-25f3a25c9bc0

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_6d.hex_dd.Thm_Nikodym_LowerBound_quotDim_lt_of_lt


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {Q Q' q : Ideal (MvPolynomial (Fin N) K)} [Q.IsPrime] [Q'.IsPrime]
    [q.IsPrime] {k : ℕ} (hQ : quotDim Q = k) (hQ' : quotDim Q' = k) (hne : Q ≠ Q') (hQq : Q ≤ q)
    (hQ'q : Q' ≤ q) : quotDim q ≤ k - 1 := by
  rcases hQq.lt_or_eq with hlt | heq
  · have := quotDim_lt_of_lt hlt
    omega
  · subst heq
    have := quotDim_lt_of_lt (lt_of_le_of_ne hQ'q hne.symm)
    omega
end Nikodym.LowerBound
