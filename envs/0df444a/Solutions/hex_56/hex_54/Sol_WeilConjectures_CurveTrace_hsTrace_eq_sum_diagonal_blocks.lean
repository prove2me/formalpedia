-- Prove2me | solution 1 for WeilConjectures.CurveTrace.hsTrace_eq_sum_diagonal_blocks
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:24:28.478665+00:00
-- url     : https://prove2.me/submissions/d5d2609c-9903-4faf-afef-2ba07e61e226

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_7a.hex_6e.Def_WeilConjectures_CurveTrace_PerfectFiniteFamilyTrace
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

section

noncomputable section

set_option autoImplicit false

open LinearMap

open scoped DirectSum

namespace WeilConjectures.CurveTrace

variable {R B : Type*} [Ring R] [AddCommGroup B] [Module R B]
  [Module.Finite R B] [Module.Projective R B]

theorem _root_.WeilConjectures.CurveTrace.hsTrace_sum {ι : Type*} (s : Finset ι) (f : ι → B →ₗ[R] B) :
    WeilConjectures.CurveTrace.hsTrace (∑ i ∈ s, f i) = ∑ i ∈ s, WeilConjectures.CurveTrace.hsTrace (f i) :=
  map_sum WeilConjectures.CurveTrace.hsTraceAddHom f s

variable {ι : Type*} [Fintype ι] (P : ι → Type*)
  [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
  (j : ∀ i, P i →ₗ[R] B) (p : ∀ i, B →ₗ[R] P i)
  (hid : ∑ i, (j i).comp (p i) = LinearMap.id)

include hid in
theorem _root_.solution (b : B →ₗ[R] B) :
    WeilConjectures.CurveTrace.hsTrace b = ∑ i, WeilConjectures.CurveTrace.hsTrace (((p i).comp b).comp (j i)) := by
  have hb : b = ∑ i, (b.comp (j i)).comp (p i) := by
    calc
      b = b.comp (∑ i, (j i).comp (p i)) := by rw [hid, comp_id]
      _ = ∑ i, (b.comp (j i)).comp (p i) := by
        ext x
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  conv_lhs => rw [hb]
  rw [WeilConjectures.CurveTrace.hsTrace_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (WeilConjectures.CurveTrace.hsTrace_comp_comm (p i) (b.comp (j i))).trans (by rw [comp_assoc])

end WeilConjectures.CurveTrace

end

end
