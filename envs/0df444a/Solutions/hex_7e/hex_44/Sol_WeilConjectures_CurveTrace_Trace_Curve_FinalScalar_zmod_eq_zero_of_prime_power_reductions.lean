-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Trace.Curve.FinalScalar.zmod_eq_zero_of_prime_power_reductions
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.408677+00:00
-- url     : https://prove2.me/submissions/a9b7f6ac-533e-45cd-9128-d347c962df67

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

set_option Elab.async false

set_option maxHeartbeats 400000

open scoped BigOperators

namespace WeilConjectures.CurveTrace.Trace.Curve.FinalScalar


variable {A B : Type*} [CommRing A] [CommRing B]
  (G : Type*) [Group G] [Fintype G]

theorem _root_.solution (n : ℕ) [NeZero n] (x : ZMod n)
    (hx : ∀ (ℓ ν : ℕ) (_ : ℓ.Prime) (hdiv : ℓ ^ (ν + 1) ∣ n),
      ZMod.castHom hdiv (ZMod (ℓ ^ (ν + 1))) x = 0) : x = 0 := by
  have hval : n ∣ x.val := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd x.val n).2
    intro ℓ k hℓ hdiv
    cases k with
    | zero => simp
    | succ ν =>
      letI : NeZero ℓ := ⟨hℓ.ne_zero⟩
      have hred := hx ℓ ν hℓ hdiv
      rw [← ZMod.natCast_zmod_val x, map_natCast] at hred
      exact (ZMod.natCast_eq_zero_iff _ _).1 hred
  have hcast : (x.val : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hval
  simpa only [ZMod.natCast_zmod_val] using hcast

end WeilConjectures.CurveTrace.Trace.Curve.FinalScalar

end

end
