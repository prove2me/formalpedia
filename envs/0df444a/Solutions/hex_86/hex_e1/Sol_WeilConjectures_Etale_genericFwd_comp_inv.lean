-- Prove2me | solution 1 for WeilConjectures.Etale.genericFwd_comp_inv
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T02:33:33.34598+00:00
-- url     : https://prove2.me/submissions/300c5c4b-e10c-4d90-8cce-8f8d310412f6

import Mathlib
import Definitions.hex_6a.hex_15.Def_WeilConjectures_Etale_BijectiveGenericFwdDefsHeavy3
import Theorems.hex_3d.hex_eb.Thm_WeilConjectures_Etale_genericFwd_comp_invB_prime
import Theorems.hex_1f.hex_eb.Thm_WeilConjectures_Etale_genericFwd_invO1
import Theorems.hex_2a.hex_fa.Thm_WeilConjectures_Etale_genericInvS_tmul

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.genericFwd_comp_inv`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  (π : A) (πB : B) (e d : ℕ) (w : Bˣ) (hw : algebraMap A B π = w * πB ^ e)

local notation "A₁" => AdjoinRoot (X ^ e - C π)
local notation "O₁" => AdjoinRoot (X ^ (e * d) - C π)
local notation "B'" => AdjoinRoot (X ^ e - C (w : B))
local notation "R₁" => B ⊗[A] O₁

omit [Algebra A B] in
private lemma mul_tmul_eq {R M N T : Type*} [CommRing R] [CommRing M] [CommRing N] [Algebra R M]
    [Algebra R N] [CommRing T] (f : M ⊗[R] N →+* T) (o : M) (b : N) :
    f (o ⊗ₜ[R] (1 : N)) * f ((1 : M) ⊗ₜ[R] b) = f (o ⊗ₜ[R] b) := by
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

set_option maxHeartbeats 500000 in
/-- `genericFwd` is a left inverse of `genericInv` -/
theorem _root_.solution (hπB : IsUnit (algebraMap R₁ (Localization.Away (algebraMap A R₁ π))
      ((algebraMap B R₁) πB))) :
    (genericFwd π πB e d w hw).comp (genericInv π πB e d w hw hπB) = RingHom.id _ := by
  let _ := (adjoinRootPowMap π e d).toAlgebra
  let _ := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A (O₁ ⊗[A₁] B') π))
  refine RingHom.ext fun r => ?_
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul o b =>
    simp only [RingHom.comp_apply, RingHom.id_apply, genericInv, IsLocalization.Away.lift,
      IsLocalization.lift_eq]
    have hb := RingHom.congr_fun (WeilConjectures.Etale.genericFwd_comp_invB_prime π πB e d w hw hπB) b
    simp only [RingHom.comp_apply] at hb
    rw [genericInvS_tmul, map_mul, hb, WeilConjectures.Etale.genericFwd_invO1]
    exact mul_tmul_eq (algebraMap _ _) o b
  | add x y hx hy => simp only [map_add] at hx hy ⊢; rw [hx, hy]

end WeilConjectures.Etale

end
