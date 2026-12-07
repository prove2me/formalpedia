-- Prove2me | solution 2 for WeilConjectures.CurveTrace.Balanced.hsTrace_tensorEnd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.896849+00:00
-- url     : https://prove2.me/submissions/df9d033a-491b-4e6a-8c50-ea4a52413399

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
import Definitions.hex_df.hex_7f.Def_WeilConjectures_CurveTrace_PerfectBalancedTrace
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.CurveTrace.Balanced

variable (k A N : Type*) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
  [Module.Finite k N] [Module.Projective k N]

@[simp] lemma _root_.WeilConjectures.CurveTrace.Balanced.coefficientCharacter_mk (a : Aᵐᵒᵖ) :
    WeilConjectures.CurveTrace.Balanced.coefficientCharacter k A N (WeilConjectures.CurveTrace.traceQuotMk a) =
      WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace (Algebra.lsmul k k N (MulOpposite.unop a))) := rfl

variable {k A N}

variable {M : Type*} [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k Aᵐᵒᵖ M]
  [Module.Finite Aᵐᵒᵖ M] [Module.Projective Aᵐᵒᵖ M]

theorem _root_.solution (f : M →ₗ[Aᵐᵒᵖ] M) :
    letI := WeilConjectures.CurveTrace.Balanced.finite_tensor (k := k) (A := A) (M := M) (N := N)
    letI := WeilConjectures.CurveTrace.Balanced.projective_tensor (k := k) (A := A) (M := M) (N := N)
    WeilConjectures.CurveTrace.traceQuotAddEquiv (WeilConjectures.CurveTrace.hsTrace (WeilConjectures.CurveTrace.Balanced.tensorEnd (k := k) (N := N) f)) =
      WeilConjectures.CurveTrace.Balanced.coefficientCharacter k A N (WeilConjectures.CurveTrace.hsTrace f) := by
  let := WeilConjectures.CurveTrace.Balanced.finite_tensor (k := k) (A := A) (M := M) (N := N)
  let := WeilConjectures.CurveTrace.Balanced.projective_tensor (k := k) (A := A) (M := M) (N := N)
  let b := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := Aᵐᵒᵖ) (M := M)
  let c := WeilConjectures.CurveTrace.SomeDualBasis.ofFiniteProjective (R := k) (M := N)
  rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis (WeilConjectures.CurveTrace.Balanced.dualBasis b.toDualBasis c.toDualBasis),
    WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis b.toDualBasis, WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.DualBasis.trace,
    WeilConjectures.CurveTrace.traceQuotAddEquiv_mk]
  simp only [WeilConjectures.CurveTrace.DualBasis.rawTrace, map_sum]
  simp only [WeilConjectures.CurveTrace.Balanced.coefficientCharacter_mk]
  conv_rhs => arg 2; ext i; rw [WeilConjectures.CurveTrace.hsTrace_eq_of_dualBasis c.toDualBasis,
    WeilConjectures.CurveTrace.DualBasis.trace, WeilConjectures.CurveTrace.traceQuotAddEquiv_mk]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rfl

end WeilConjectures.CurveTrace.Balanced

end

end
