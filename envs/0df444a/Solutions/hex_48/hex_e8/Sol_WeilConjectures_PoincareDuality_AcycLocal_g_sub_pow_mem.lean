-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.g_sub_pow_mem
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:03.659687+00:00
-- url     : https://prove2.me/submissions/4fb00cd3-387b-4c34-b115-a42aab856793

import Mathlib
import Theorems.hex_d8.hex_75.Thm_WeilConjectures_PoincareDuality_AcycLocal_ker_resA1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.g_sub_pow_mem`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

section Residue

variable {A : Type} [CommRing A] [IsLocalRing A] (P : Ideal A[X]) [hPm : P.IsMaximal]
  (hP : P.comap C = maximalIdeal A)

end Residue

section A1

variable {A : Type} [CommRing A] [IsLocalRing A] [IsSepClosed (ResidueField A)]
  (P : Ideal A[X]) [hPm : P.IsMaximal] (hP : P.comap C = maximalIdeal A)

variable (g : A[X])
  (hgm : letI := kxAlg P hP; g.map (residue A) = minpoly (ResidueField A) (xbar P))

lemma resA1_mk (p : A[X]) : resA1 P hP g hgm (AdjoinRoot.mk g p) = Ideal.Quotient.mk P p := by
  rw [resA1, AdjoinRoot.lift_mk]
  have h : (eval₂RingHom (algebraMap A (Kx P)) (xbar P)) = (Ideal.Quotient.mk P) := by
    refine Polynomial.ringHom_ext (fun c ↦ ?_) ?_ <;> simp [xbar]; rfl
  exact RingHom.congr_fun h p

lemma resA1_root : resA1 P hP g hgm (AdjoinRoot.root g) = xbar P := AdjoinRoot.lift_root _

include hgm in

/-- A monic polynomial is a power modulo the maximal ideal -/
theorem _root_.solution : ∃ d : ℕ, g.map (algebraMap A (A1 g)) - (X - C (AdjoinRoot.root g)) ^ d ∈
    ((maximalIdeal A).map (algebraMap A (A1 g))).map C := by
  letI := kxAlg P hP
  haveI := kx_finite P hP
  haveI : Algebra.IsAlgebraic (ResidueField A) (Kx P) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨n, hn⟩ := IsPurelyInseparable.minpoly_eq_X_sub_C_pow (ResidueField A)
    (ringExpChar (ResidueField A)) (xbar P)
  refine ⟨ringExpChar (ResidueField A) ^ n, ?_⟩
  rw [← ker_resA1 P hP g hgm, ← Polynomial.ker_mapRingHom, RingHom.mem_ker, map_sub]
  simp only [coe_mapRingHom]
  rw [Polynomial.map_map, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, resA1_root]
  have e : (resA1 P hP g hgm).comp (algebraMap A (A1 g)) =
      (algebraMap (ResidueField A) (Kx P)).comp (residue A) := by
    ext c; exact resA1_mk P hP g hgm (C c)
  rw [e, ← Polynomial.map_map, hgm, hn, sub_self]

end A1

end WeilConjectures.PoincareDuality.AcycLocal
end

end
