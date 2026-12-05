-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finite_Hc
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:28:53.373698+00:00
-- url     : https://prove2.me/submissions/8e685f49-37f7-4339-851c-d07ede3d4cf2

import Mathlib
import Definitions.hex_ec.hex_16.Def_WeilConjectures_CurveTrace_HcCurve
import Definitions.hex_d4.hex_2d.Def_WeilConjectures_CurveTrace_HcBasicHeavy1
import Definitions.hex_40.hex_2f.Def_WeilConjectures_CurveTrace_HcBasicHeavy3
import Definitions.hex_47.hex_4d.Def_WeilConjectures_CurveTrace_HcCoeffHeavy4

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.finite_Hc`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable {X Z : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (i : Z ⟶ X) [IsClosedImmersion i] [IsFinite (i ≫ c)]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

include c hn in

/-- Compactly supported cohomology of an open curve with $\mathbb Z/n$ coefficients is finite -/
theorem _root_.solution (q : ℕ) : Finite (Hc i (const X (zmodAb.{0} n)) q) := by
  rcases q with _ | _ | q
  · have := finite_H_const_zero (X := X) n
    exact Finite.of_injective _ (HcToH_zero_injective i _)
  · have := finite_H_zero_Z c i n
    have := finite_H_const_one c n hn
    have : Finite (HcToH i (const X (zmodAb.{0} n)) 1).ker := by
      rw [← range_bdryZ]
      exact Finite.of_surjective _ (bdryZ i _).rangeRestrict_surjective
    have : Finite (HcToH i (const X (zmodAb.{0} n)) 1).range := Subtype.finite
    exact finite_of_finite_ker_range (HcToH i _ 1)
  · have := finite_H_const c n hn (q + 2)
    exact (HcEquivOfTwoLe i c _ q).toEquiv.finite_iff.2 this

end WeilConjectures.CurveTrace
end

end
