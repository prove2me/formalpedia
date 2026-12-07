-- Prove2me | solution 1 for WeilConjectures.CurveTrace.hsTrace_eq_add_of_splitting
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:23:52.568863+00:00
-- url     : https://prove2.me/submissions/6377b554-e819-4be5-807c-448b77922478

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.hsTrace_eq_add_of_splitting`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open LinearMap

namespace WeilConjectures.CurveTrace

variable {R M N A B C : Type*} [Ring R]

section Chosen

variable [AddCommGroup M] [Module R M]

attribute [instance] SomeDualBasis.fintype

end Chosen

section Trace

variable [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]

/-- Additivity of the Hattori–Stallings trace on split short exact sequences -/
theorem _root_.solution [Module.Finite R A] [Module.Projective R A]
    [Module.Finite R B] [Module.Projective R B] [Module.Finite R C] [Module.Projective R C]
    (i : A →ₗ[R] B) (p : B →ₗ[R] C) (r : B →ₗ[R] A) (s : C →ₗ[R] B)
    (hri : r.comp i = LinearMap.id) (hps : p.comp s = LinearMap.id)
    (hid : i.comp r + s.comp p = LinearMap.id)
    {a : A →ₗ[R] A} {b : B →ₗ[R] B} {c : C →ₗ[R] C}
    (hi : b.comp i = i.comp a) (hp : p.comp b = c.comp p) :
    hsTrace b = hsTrace a + hsTrace c := by
  have hb : b = (b.comp i).comp r + (b.comp s).comp p := by
    calc
      b = b.comp (i.comp r + s.comp p) := by rw [hid, comp_id]
      _ = b.comp (i.comp r) + b.comp (s.comp p) := comp_add _ _ _
      _ = (b.comp i).comp r + (b.comp s).comp p := by rw [comp_assoc, comp_assoc]
  rw [hb, hsTrace_add]
  have h1 : hsTrace ((b.comp i).comp r) = hsTrace a := by
    rw [hsTrace_comp_comm r (b.comp i), hi, ← comp_assoc, hri, id_comp]
  have h2 : hsTrace ((b.comp s).comp p) = hsTrace c := by
    rw [hsTrace_comp_comm p (b.comp s), ← comp_assoc, hp, comp_assoc, hps, comp_id]
  rw [h1, h2]

end Trace

end WeilConjectures.CurveTrace
end

end
