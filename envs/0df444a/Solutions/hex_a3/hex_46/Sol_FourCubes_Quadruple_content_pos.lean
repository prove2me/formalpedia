-- Prove2me | solution 1 for FourCubes.Quadruple.content_pos
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:49:20.589038+00:00
-- url     : https://prove2.me/submissions/db3146d0-be2e-4a05-878e-471db69a35fe

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor

set_option autoImplicit false


section

/-!
# The exact content of the auxiliary cubic

Here "content" means the positive gcd of the coordinates at an integer point.
The identities and gcd computations are in the ordinary integers.
-/

namespace FourCubes
































namespace Quadruple







theorem _root_.solution {q : Quadruple ℤ} (h : q ≠ ⟨0, 0, 0, 0⟩) : 0 < q.content := by
  have hn : Int.gcd (igcd q.x q.y) (igcd q.z q.w) ≠ 0 := by
    intro he
    obtain ⟨h1,h2⟩ := Int.gcd_eq_zero_iff.mp he
    have hxy : q.x.gcd q.y = 0 := by
      unfold igcd at h1
      exact_mod_cast h1
    have hzw : q.z.gcd q.w = 0 := by
      unfold igcd at h2
      exact_mod_cast h2
    obtain ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp hxy
    obtain ⟨hz, hw⟩ := Int.gcd_eq_zero_iff.mp hzw
    exact h (Quadruple.ext hx hy hz hw)
  unfold content igcd
  exact_mod_cast Nat.pos_of_ne_zero hn



end Quadruple

namespace Recovery







































end Recovery
end FourCubes

end
