-- Prove2me | solution 1 for WeilConjectures.Curve.exists_local_principal
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:36.947944+00:00
-- url     : https://prove2.me/submissions/f4a27aed-6396-450d-b600-80660d7d4655

import Mathlib
import Definitions.hex_b3.hex_5f.Def_WeilConjectures_Curve_LocalPrincipal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Curve.exists_local_principal`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open IsDedekindDomain WithZero

namespace WeilConjectures.Curve

variable {B L : Type*} [CommRing B] [IsDedekindDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L]

/-- Divisors on a Dedekind domain are locally principal -/
theorem _root_.solution (T : Finset (HeightOneSpectrum B)) (n : HeightOneSpectrum B → ℤ)
    (hn : ∀ v ∉ T, n v = 0) (P : Ideal B) [hP : P.IsPrime] :
    ∃ s ∉ P, ∃ x : L, x ≠ 0 ∧
      ∀ v : HeightOneSpectrum B, s ∉ v.asIdeal → v.valuation L x = exp (-(n v)) := by
  classical
  by_cases hT : ∃ v₀ ∈ T, v₀.asIdeal = P
  · obtain ⟨v₀, hv₀T, rfl⟩ := hT
    obtain ⟨π, hπ⟩ := HeightOneSpectrum.intValuation_exists_uniformizer v₀
    have hπ0 : π ≠ 0 := fun h ↦ by rw [h, map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
    let Z := (finite_mem_asIdeal hπ0).toFinset
    obtain ⟨s, hs, hsR⟩ := exists_mem_inf_not_mem (P := v₀.asIdeal) ((T ∪ Z).erase v₀)
      fun v hv hle ↦ (Finset.ne_of_mem_erase hv) (asIdeal_le_iff.1 hle)
    refine ⟨s, hs, algebraMap B L π ^ (n v₀), zpow_ne_zero _
      ((map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hπ0), fun v hv ↦ ?_⟩
    rw [map_zpow₀, HeightOneSpectrum.valuation_of_algebraMap]
    by_cases hvv : v = v₀
    · subst hvv
      rw [hπ, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
    · have hvR : v ∉ (T ∪ Z).erase v₀ := fun h ↦ hv (hsR v h)
      simp only [Finset.mem_erase, Finset.mem_union, not_and, not_or] at hvR
      obtain ⟨hvT, hvZ⟩ := hvR hvv
      have h1 : v.intValuation π = 1 :=
        (HeightOneSpectrum.intValuation_eq_one_iff).2 fun h ↦ hvZ (by simpa [Z] using h)
      rw [h1, one_zpow, hn v hvT, neg_zero, exp_zero]
  · push Not at hT
    obtain ⟨s, hs, hsR⟩ := exists_mem_inf_not_mem (P := P) T fun v hv hle ↦ by
      by_cases hP0 : P = ⊥
      · subst hP0
        exact v.ne_bot (le_bot_iff.1 hle)
      · have hPm : P.IsMaximal := hP.isMaximal hP0
        exact hT v hv (v.isMaximal.eq_of_le hPm.ne_top hle)
    refine ⟨s, hs, 1, one_ne_zero, fun v hv ↦ ?_⟩
    have hvT : v ∉ T := fun h ↦ hv (hsR v h)
    rw [map_one, hn v hvT, neg_zero, exp_zero]

end WeilConjectures.Curve

end
