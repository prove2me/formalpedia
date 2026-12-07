-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Balanced.hsTrace_weightedTensorEnd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:21.411488+00:00
-- url     : https://prove2.me/submissions/6536a29a-9513-4cd6-85e2-96819fe3f4f9

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b6.hex_d6.Def_WeilConjectures_CurveTrace_PerfectBalanced
import Definitions.hex_87.hex_aa.Def_WeilConjectures_CurveTrace_PerfectBalancedProjective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
import Definitions.hex_e5.hex_0b.Def_WeilConjectures_CurveTrace_PerfectWeightedCharacter
import Definitions.hex_b8.hex_a7.Def_WeilConjectures_CurveTrace_PerfectWeightedTensorTrace
set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Module.Finite k N] [Module.Projective k N]

@[simp] theorem _root_.WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter_mk (t : N →ₗ[A] N) (a : Aᵐᵒᵖ) :
    WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter k A N t (WeilConjectures.CurveTrace.traceQuotMk a) =
      WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace ((t.restrictScalars k).comp (Algebra.lsmul k k N (MulOpposite.unop a)))) := rfl

end WeilConjectures.CurveTrace.Balanced

end

end

section

noncomputable section

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Module.Finite k N] [Module.Projective k N]
  {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M]

variable [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]

theorem _root_.solution (f : M →ₗ[Aᵐᵒᵖ] M) (t : N →ₗ[A] N) :
    letI := WeilConjectures.CurveTrace.Balanced.finite_tensor (k := k) (A := A) (M := M) (N := N)
    letI := WeilConjectures.CurveTrace.Balanced.projective_tensor (k := k) (A := A) (M := M) (N := N)
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.Balanced.weightedTensorEnd k A N f t)) =
      WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter k A N t (WeilConjectures.CurveTrace.hsTrace f) := by
  let := WeilConjectures.CurveTrace.Balanced.finite_tensor (k := k) (A := A) (M := M) (N := N)
  let := WeilConjectures.CurveTrace.Balanced.projective_tensor (k := k) (A := A) (M := M) (N := N)
  let b := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := Aᵐᵒᵖ) (M := M)
  let c := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := k) (M := N)
  rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis (WeilConjectures.CurveTrace.Balanced.dualBasis b.toDualBasis c.toDualBasis),
    WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis b.toDualBasis, WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.DualBasis.trace,
    WeilConjectures.CurveTrace.traceQuotAddEquiv_mk]
  simp only [WeilConjectures.CurveTrace.DualBasis.rawTrace, map_sum, WeilConjectures.CurveTrace.Balanced.weightedCoefficientCharacter_mk]
  conv_rhs => arg 2; ext i; rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis c.toDualBasis,
    WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.traceQuotAddEquiv_mk]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change c.toDualBasis.coord j
      (MulOpposite.unop (b.toDualBasis.coord i (f (b.toDualBasis.base i))) • t (c.toDualBasis.base j)) =
    c.toDualBasis.coord j
      (t (MulOpposite.unop (b.toDualBasis.coord i (f (b.toDualBasis.base i))) • c.toDualBasis.base j))
  rw [t.map_smul]

end WeilConjectures.CurveTrace.Balanced

end

end
