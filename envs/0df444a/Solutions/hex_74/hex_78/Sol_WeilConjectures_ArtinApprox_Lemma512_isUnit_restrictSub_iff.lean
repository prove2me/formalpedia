-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.Lemma512.isUnit_restrictSub_iff
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:08:33.889315+00:00
-- url     : https://prove2.me/submissions/efad3e50-694f-436a-a912-6978f2a8da2b

import Mathlib
import Definitions.hex_84.hex_50.Def_WeilConjectures_ArtinApprox_Lemma512Restrict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.Lemma512.isUnit_restrictSub_iff`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox.Lemma512

open MvPowerSeries IsLocalRing
open WeilConjectures.ArtinApprox.Formal

universe u

variable {K : Type u} [Field K] {n : ℕ}

section Local

variable {R : Subalgebra K (MvPowerSeries (Fin (n + 1)) K)} [hR : HenselianLocalRing R]

/-- Units of the restricted subalgebra -/
theorem _root_.solution
    (hmax : ∀ x : R, x ∈ @maximalIdeal R _ hR.toIsLocalRing ↔
      constantCoeff (x : MvPowerSeries (Fin (n + 1)) K) = 0)
    (a : restrictSub R) : IsUnit a ↔ constantCoeff (a : MvPowerSeries (Fin n) K) ≠ 0 := by
  constructor
  · intro ha
    have := ha.map (restrictSub R).val
    rwa [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero] at this
  · intro ha
    have hu : IsUnit (restrictSubToSub R a) := by
      by_contra hn
      have hm : restrictSubToSub R a ∈ @maximalIdeal R _ hR.toIsLocalRing :=
        (@mem_maximalIdeal R _ hR.toIsLocalRing _).2 hn
      rw [hmax, coe_restrictSubToSub, constantCoeff_incl] at hm
      exact ha hm
    obtain ⟨v, hv⟩ := hu
    have h1 : ((↑(v⁻¹ : Rˣ) : R) : MvPowerSeries (Fin (n + 1)) K) *
        incl K n (a : MvPowerSeries (Fin n) K) = 1 := by
      have := congrArg Subtype.val v.inv_mul
      rw [Subalgebra.coe_mul, hv, coe_restrictSubToSub] at this
      exact this
    have h2 : incl K n (a : MvPowerSeries (Fin n) K) *
        incl K n ((a : MvPowerSeries (Fin n) K)⁻¹) = 1 := by
      rw [← map_mul, MvPowerSeries.mul_inv_cancel _ ha, map_one]
    have h3 : incl K n ((a : MvPowerSeries (Fin n) K)⁻¹) =
        ((↑(v⁻¹ : Rˣ) : R) : MvPowerSeries (Fin (n + 1)) K) := by
      calc incl K n ((a : MvPowerSeries (Fin n) K)⁻¹)
          = (((↑(v⁻¹ : Rˣ) : R) : MvPowerSeries (Fin (n + 1)) K) *
              incl K n (a : MvPowerSeries (Fin n) K)) *
            incl K n ((a : MvPowerSeries (Fin n) K)⁻¹) := by rw [h1, one_mul]
        _ = _ := by rw [mul_assoc, h2, mul_one]
    have hmem : (a : MvPowerSeries (Fin n) K)⁻¹ ∈ restrictSub R := by
      rw [mem_restrictSub, h3]
      exact (↑(v⁻¹ : Rˣ) : R).2
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, OneMemClass.coe_one]
    exact MvPowerSeries.mul_inv_cancel _ ha

end Local

end WeilConjectures.ArtinApprox.Lemma512
end

end
