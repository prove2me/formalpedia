-- Prove2me | solution 1 for DiazModulus.two_by_three_configuration_of_degree_add_five_le_two_mul_finrank
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:29.840728+00:00
-- url     : https://prove2.me/submissions/d2be0361-870e-4f1e-a8ad-1c71a8d95b89

import Mathlib
import Theorems.hex_59.hex_38.Thm_DiazModulus_two_by_three_configuration_of_pencil_kernel

open Polynomial

namespace DiazModulus

theorem two_by_three_configuration_of_degree_add_five_le_two_mul_finrank_aux_mem {k : Type*} [Field k] {z : k[X]} {j : ℕ}
    (hz : z ∈ degreeLT k j) : X * z ∈ degreeLT k (j + 1) := by
  rw [mem_degreeLT] at hz ⊢
  by_cases h0 : z = 0
  · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
  rw [degree_mul, degree_X]
  rw [degree_eq_natDegree h0] at hz ⊢
  have : z.natDegree < j := by exact_mod_cast hz
  exact_mod_cast (by omega : 1 + z.natDegree < j + 1)

theorem two_by_three_configuration_of_degree_add_five_le_two_mul_finrank_aux_li (k : Type*) [Field k] :
    LinearIndependent k ![(1 : k[X]), X] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e0 := congrArg (fun p => coeff p 0) hst
  have e1 := congrArg (fun p => coeff p 1) hst
  simp [coeff_one] at e0 e1
  exact ⟨e0, e1⟩

/-- Setting of Theorem D: a space of dimension `n` and degree `≤ m` with `m ≤ 2n − 5` has a configuration
(pencil `(1, X)`, `Z = {z ∈ F ∩ P_{m−1} : Xz ∈ F}` of dimension `≥ 2n − m − 2 ≥ 3`). -/
theorem two_by_three_configuration_of_degree_add_five_le_two_mul_finrank {k : Type*} [Field k] (n m : ℕ) (F : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n) (hm : m + 5 ≤ 2 * n) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  let μ : k[X] →ₗ[k] k[X] := LinearMap.mulLeft k X
  have hμ : ∀ p, μ p = X * p := fun p => rfl
  have hinj : Function.Injective μ := fun p q h => by
    simpa [hμ, X_ne_zero] using h
  let G := F.map μ
  let Z := (F ⊓ G).comap μ
  have hG : Module.finrank k G = n := by
    rw [← hdim]; exact (Submodule.equivMapOfInjective μ hinj F).finrank_eq.symm
  have hZ : Module.finrank k Z = Module.finrank k (F ⊓ G : Submodule k k[X]) := by
    have hmc : Z.map μ = F ⊓ G :=
      Submodule.map_comap_eq_of_le (le_trans inf_le_right (LinearMap.map_le_range))
    rw [← hmc]; exact (Submodule.equivMapOfInjective μ hinj Z).finrank_eq
  have hsup : F ⊔ G ≤ degreeLT k (m + 2) := by
    refine sup_le (le_trans hF (degreeLT_mono (by omega))) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact two_by_three_configuration_of_degree_add_five_le_two_mul_finrank_aux_mem (hF hp)
  have : FiniteDimensional k F :=
    Submodule.finiteDimensional_of_le hF
  have : FiniteDimensional k G := Module.Finite.map F μ
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq F G
  have h2 : Module.finrank k (F ⊔ G : Submodule k k[X]) ≤ m + 2 := by
    have := Submodule.finrank_mono hsup
    rw [(degreeLTEquiv k (m + 2)).finrank_eq] at this
    simpa using this
  refine two_by_three_configuration_of_pencil_kernel F 1 X (two_by_three_configuration_of_degree_add_five_le_two_mul_finrank_aux_li k) Z (by omega) ?_
  intro z hz
  have hz' : X * z ∈ F ⊓ G := hz
  obtain ⟨hzF, p, hp, hpz⟩ := hz'
  have : p = z := hinj hpz
  subst this
  exact ⟨by simpa using hp, hzF⟩

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (n m : ℕ) (F : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n) (hm : m + 5 ≤ 2 * n) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F :=
  DiazModulus.two_by_three_configuration_of_degree_add_five_le_two_mul_finrank n m F hF hdim hm
