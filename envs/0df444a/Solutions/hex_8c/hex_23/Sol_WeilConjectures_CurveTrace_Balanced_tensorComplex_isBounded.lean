-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Balanced.tensorComplex_isBounded
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:21.402411+00:00
-- url     : https://prove2.me/submissions/6455b4c6-3c47-4845-a861-999219aa0f5d

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_48.hex_c5.Def_WeilConjectures_CurveTrace_PerfectBalancedComplex
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffModule
attribute [local instance] WeilConjectures.CurveTrace.Balanced.coeffTower

section

noncomputable section

open CategoryTheory

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

omit [IsScalarTower k A N] in
theorem _root_.solution {C : CochainComplex (ModuleCat Aᵐᵒᵖ) ℤ}
    (hC : WeilConjectures.CurveTrace.IsBounded C) : WeilConjectures.CurveTrace.IsBounded (WeilConjectures.CurveTrace.Balanced.tensorComplex k A N C) := by
  obtain ⟨S, hS⟩ := hC
  refine ⟨S, fun i hi => ?_⟩
  let := hS i hi
  change Subsingleton (WeilConjectures.CurveTrace.Balanced.Tensor k A (C.X i) N)
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨x, rfl⟩ := (WeilConjectures.CurveTrace.Balanced.relations k A (C.X i) N).mkQ_surjective z
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    change WeilConjectures.CurveTrace.Balanced.mk k A (C.X i) N m n = 0
    rw [Subsingleton.elim m 0]
    simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

end WeilConjectures.CurveTrace.Balanced

end

end
