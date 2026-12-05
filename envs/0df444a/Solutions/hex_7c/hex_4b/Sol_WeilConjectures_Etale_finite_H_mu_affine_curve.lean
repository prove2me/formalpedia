-- Prove2me | solution 1 for WeilConjectures.Etale.finite_H_mu_affine_curve
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:36:20.032538+00:00
-- url     : https://prove2.me/submissions/53cacef2-0160-4d56-ba97-0158148bddfc

import Mathlib
import Theorems.hex_02.hex_55.Thm_AlgebraicGeometry_units_quotient_pow_finite_of_isIntegral
import Theorems.hex_0a.hex_ee.Thm_WeilConjectures_Etale_affineCurve_H2_mu_subsingleton_of_divisible
import Theorems.hex_65.hex_56.Thm_WeilConjectures_Etale_affineCurve_pic_torsion_finite
import Theorems.hex_b5.hex_b7.Thm_WeilConjectures_Etale_constant_zmod_iso_mu
import Theorems.hex_d1.hex_db.Thm_WeilConjectures_Etale_finite_h0_constant_zmod
import Theorems.hex_9f.hex_db.Thm_WeilConjectures_Etale_kummer_long_exact_affine_curve
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finite_H_mu_affine_curve`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures WeilConjectures.Etale in

/-- $H^q(X,\mu_n)$ is finite for an affine smooth curve -/
theorem _root_.solution
    {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}} [IsIntegral X] [IsAffine X]
    (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c]
    (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) (q : ℕ) :
    Finite ((mu X n).H q) := by
  have hsm : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have hconn : ConnectedSpace X :=
    connectedSpace_iff_univ.2 (IrreducibleSpace.isIrreducible_univ X).isConnected
  match q with
  | 0 =>
    obtain ⟨e⟩ := WeilConjectures.Etale.constant_zmod_iso_mu c n hn
    have := WeilConjectures.Etale.finite_h0_constant_zmod X n
    exact Finite.of_injective (Sheaf.H.map e.inv 0) (fun a b h ↦ by
      have h' := congrArg (Sheaf.H.map e.hom 0) h
      rwa [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, e.inv_hom_id,
        Sheaf.H.map_id_apply, Sheaf.H.map_id_apply] at h')
  | 1 =>
    exact (WeilConjectures.Etale.kummer_long_exact_affine_curve c n hn).1
      (AlgebraicGeometry.units_quotient_pow_finite_of_isIntegral k X c n
        (Nat.pos_of_ne_zero (NeZero.ne n)))
      (WeilConjectures.Etale.affineCurve_pic_torsion_finite c n (NeZero.ne n) hn)
  | 2 =>
    have := WeilConjectures.Etale.affineCurve_H2_mu_subsingleton_of_divisible c n hn
    exact Finite.of_subsingleton
  | m + 3 =>
    have := (WeilConjectures.Etale.kummer_long_exact_affine_curve c n hn).2.2 m
    exact Finite.of_subsingleton
end

end
