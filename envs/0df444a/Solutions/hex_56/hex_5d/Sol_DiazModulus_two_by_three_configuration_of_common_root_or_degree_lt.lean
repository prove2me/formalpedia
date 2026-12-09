-- Prove2me | solution 1 for DiazModulus.two_by_three_configuration_of_common_root_or_degree_lt
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:28:28.73479+00:00
-- url     : https://prove2.me/submissions/b85a3e49-3cb9-4c85-b51e-9d85fb18485e

import Mathlib
import Theorems.hex_78.hex_cf.Thm_DiazModulus_two_by_three_configuration_of_degree_add_five_le_two_mul_finrank
import Theorems.hex_b4.hex_05.Thm_DiazModulus_two_by_three_configuration_of_mul_common_factor

open Polynomial

namespace DiazModulus

/-- If `F ⊆ P_{2n−4}` (dim `n ≥ 6`) has a common zero in `k` or no element of exact degree
`2n − 4`, then `F` has a configuration (divide out, then `two_by_three_configuration_of_degree_add_five_le_two_mul_finrank`). -/
theorem two_by_three_configuration_of_common_root_or_degree_lt {k : Type*} [Field k] (n : ℕ) (hn : 6 ≤ n) (F : Submodule k k[X])
    (hF : F ≤ degreeLT k (2 * n - 3)) (hdim : Module.finrank k F = n)
    (hbad : ¬ ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = (2 * n - 4))) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  have hm1 : 2 * n - 5 + 1 = 2 * n - 4 := by omega
  by_cases hA : ∀ x : k, ∃ f ∈ F, f.eval x ≠ 0
  · have hB : ¬ ∃ f ∈ F, f.natDegree = 2 * n - 4 := fun h => hbad ⟨hA, h⟩
    push_neg at hB
    have hF' : F ≤ degreeLT k (2 * n - 5 + 1) := by
      rw [hm1]
      intro f hf
      have h1 := mem_degreeLT.mp (hF hf)
      rw [mem_degreeLT]
      by_cases h0 : f = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      rw [degree_eq_natDegree h0] at h1 ⊢
      have h2 : f.natDegree < 2 * n - 3 := by exact_mod_cast h1
      have h3 := hB f hf
      exact_mod_cast (by omega : f.natDegree < 2 * n - 4)
    exact two_by_three_configuration_of_degree_add_five_le_two_mul_finrank n (2 * n - 5) F hF' hdim (by omega)
  · push_neg at hA
    obtain ⟨a, ha⟩ := hA
    set g : k[X] := X - C a with hgdef
    have hg : g ≠ 0 := X_sub_C_ne_zero a
    let μ : k[X] →ₗ[k] k[X] := LinearMap.mulLeft k g
    have hμ : ∀ p, μ p = g * p := fun p => rfl
    have hinj : Function.Injective μ := fun p q h => by
      simpa [hμ, hg] using h
    let F' := F.comap μ
    have hdiv : ∀ f ∈ F, g * (f /ₘ g) = f := fun f hf =>
      (mul_divByMonic_eq_iff_isRoot).mpr (ha f hf)
    have hFF' : ∀ f : k[X], f ∈ F ↔ ∃ f' ∈ F', f = g * f' := by
      intro f
      constructor
      · intro hf
        refine ⟨f /ₘ g, ?_, (hdiv f hf).symm⟩
        show μ (f /ₘ g) ∈ F
        rw [hμ, hdiv f hf]; exact hf
      · rintro ⟨f', hf', rfl⟩
        exact hf'
    have hmap : F'.map μ = F := by
      refine Submodule.map_comap_eq_of_le ?_
      intro f hf
      exact ⟨f /ₘ g, hdiv f hf⟩
    have hdim' : Module.finrank k F' = n := by
      rw [← hdim, ← hmap]; exact (Submodule.equivMapOfInjective μ hinj F').finrank_eq
    have hF'le : F' ≤ degreeLT k (2 * n - 5 + 1) := by
      rw [hm1]
      intro f hf
      have h1 := mem_degreeLT.mp (hF hf)
      rw [mem_degreeLT]
      by_cases h0 : f = 0
      · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
      have hgf : (μ f) = g * f := rfl
      rw [hgf, degree_mul, degree_X_sub_C, degree_eq_natDegree h0] at h1
      rw [degree_eq_natDegree h0]
      have h2 : 1 + f.natDegree < 2 * n - 3 := by exact_mod_cast h1
      exact_mod_cast (by omega : f.natDegree < 2 * n - 4)
    exact two_by_three_configuration_of_mul_common_factor g hg F F' hFF'
      (two_by_three_configuration_of_degree_add_five_le_two_mul_finrank n (2 * n - 5) F' hF'le hdim' (by omega))

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (n : ℕ) (hn : 6 ≤ n) (F : Submodule k k[X])
    (hF : F ≤ degreeLT k (2 * n - 3)) (hdim : Module.finrank k F = n)
    (hbad : ¬ ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = (2 * n - 4))) :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F :=
  DiazModulus.two_by_three_configuration_of_common_root_or_degree_lt n hn F hF hdim hbad
