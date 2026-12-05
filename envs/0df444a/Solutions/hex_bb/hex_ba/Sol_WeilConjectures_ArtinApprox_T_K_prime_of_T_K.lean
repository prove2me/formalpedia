-- Prove2me | solution 1 for WeilConjectures.ArtinApprox.T_K_prime_of_T_K
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:14:18.053933+00:00
-- url     : https://prove2.me/submissions/e3d5ec05-e94e-4bb5-b1a3-e0866cee59ba

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.ArtinApprox.T_K_prime_of_T_K`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

namespace WeilConjectures.ArtinApprox

open IsLocalRing MvPolynomial

universe u v

section Core

variable (K : Type u) [Field K]

variable {K}

/-- Approximation for solutions with zero constant term implies the general case -/
theorem _root_.solution {n : ℕ} (h : T_K K n) : T_K' K n := by
  intro R _ hX hmax m r f ŷ hf c
  set a : Fin m → K := fun j ↦ MvPowerSeries.constantCoeff (ŷ j) with ha
  set b : Fin n ⊕ Fin m → K := Sum.elim 0 a with hb
  let f' : Fin r → MvPolynomial (Fin n ⊕ Fin m) K :=
    fun i ↦ aeval (fun v ↦ X v + C (b v)) (f i)
  let ŷ' : Fin m → MvPowerSeries (Fin n) K :=
    fun j ↦ ŷ j - algebraMap K (MvPowerSeries (Fin n) K) (a j)
  have hshift : ∀ (z : Fin m → MvPowerSeries (Fin n) K),
      (fun v ↦ Sum.elim MvPowerSeries.X z v +
          algebraMap K (MvPowerSeries (Fin n) K) (b v)) =
        Sum.elim MvPowerSeries.X fun j ↦ z j + algebraMap K (MvPowerSeries (Fin n) K) (a j) := by
    intro z
    funext v
    cases v <;> simp [hb]
  have hŷ' : ∀ j, MvPowerSeries.constantCoeff (ŷ' j) = 0 := by
    intro j
    simp [ŷ', a, MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C]
  have hŷ'eq : (fun j ↦ ŷ' j + algebraMap K (MvPowerSeries (Fin n) K) (a j)) = ŷ := by
    funext j; simp [ŷ']
  have hf' : ∀ i, aeval (Sum.elim MvPowerSeries.X ŷ') (f' i) = 0 := by
    intro i
    simp only [f']
    rw [aeval_aeval_X_add_C, hshift, hŷ'eq]
    exact hf i
  obtain ⟨yt', hyt', hc⟩ := h R hX hmax m r f' ŷ' hŷ' hf' c
  refine ⟨fun j ↦ yt' j + algebraMap K R (a j), fun i ↦ ?_, fun j ↦ ?_⟩
  · have e : (fun j ↦ ((yt' j + algebraMap K R (a j) : R) : MvPowerSeries (Fin n) K)) =
        fun j ↦ (yt' j : MvPowerSeries (Fin n) K) + algebraMap K (MvPowerSeries (Fin n) K) (a j) := by
      funext j; simp
    rw [e, ← hshift, ← aeval_aeval_X_add_C]
    exact hyt' i
  · have e : ((yt' j + algebraMap K R (a j) : R) : MvPowerSeries (Fin n) K) - ŷ j =
        (yt' j : MvPowerSeries (Fin n) K) - ŷ' j := by
      simp only [ŷ', Subalgebra.coe_add, Subalgebra.coe_algebraMap]
      ring
    rw [e]
    exact hc j

end Core

end WeilConjectures.ArtinApprox
end

end
