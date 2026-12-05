-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNorm_eq_residue_pow
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:56.900039+00:00
-- url     : https://prove2.me/submissions/2b3d0d1e-f4e9-403d-83d5-abdcd09cf595

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Norm.Defs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNorm_eq_residue_pow`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The norm of an element of a finite local artinian algebra is determined by its residue -/
theorem _root_.solution {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    [Module.Finite K B] [IsLocalRing B] [Ring.KrullDimLE 0 B]
    (x : B) (r : K)
    (hr : IsLocalRing.residue B x = IsLocalRing.residue B (algebraMap K B r)) :
    Algebra.norm K x = r ^ Module.finrank K B := by
  have hn : IsNilpotent (x - algebraMap K B r) := by
    apply Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hr, sub_self]
  let f := Algebra.lmul K B x
  have hshift : IsNilpotent (f - r • (1 : Module.End K B)) := by
    have h := hn.map (Algebra.lmul K B)
    have hscalar : Algebra.lsmul K K B r = r • (1 : Module.End K B) := by
      ext b
      rfl
    simpa only [f, map_sub, Algebra.lmul_algebraMap, hscalar] using h
  have hchar := hshift.charpoly_eq_X_pow_finrank
  have he := congrArg (Polynomial.eval (-r)) hchar
  rw [LinearMap.eval_charpoly, Polynomial.eval_pow, Polynomial.eval_X] at he
  have hneg : algebraMap K (Module.End K B) (-r) - (f - r • 1) = -f := by
    rw [Algebra.algebraMap_eq_smul_one, neg_smul]
    abel
  rw [hneg, ← neg_one_smul K f, LinearMap.det_smul, neg_eq_neg_one_mul r, mul_pow] at he
  exact ((isUnit_one.neg : IsUnit (-1 : K)).pow _).mul_left_cancel he

end WeilConjectures.PoincareDuality.TraceFK
end

end
