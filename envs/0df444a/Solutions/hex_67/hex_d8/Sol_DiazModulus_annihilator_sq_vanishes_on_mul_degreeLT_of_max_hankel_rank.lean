-- Prove2me | solution 1 for DiazModulus.annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:30:07.001161+00:00
-- url     : https://prove2.me/submissions/308155d4-9468-4a5d-a522-78f98a606855

import Mathlib
import Theorems.hex_54.hex_6c.Thm_DiazModulus_sylvester_hankel_kernel
import Theorems.hex_3f.hex_77.Thm_DiazModulus_finite_setOf_hankel_ker_finrank_lt_along_line
import Theorems.hex_9b.hex_88.Thm_DiazModulus_hankel_ker_generators_dependent_of_not_two_by_three_configuration

open Polynomial

namespace DiazModulus

theorem annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank_aux_finrank_degreeLT {k : Type*} [Field k] (n : ℕ) :
    Module.finrank k ↥(degreeLT k n) = n := by
  rw [(degreeLTEquiv k n).finrank_eq]; simp

/-- The Hankel kernel as a submodule of `k[X]`: membership and dimension. -/
theorem annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank_aux_ker {k : Type*} [Field k] (m : ℕ) (φ : k[X] →ₗ[k] k) :
    (∀ f : k[X], f ∈ (LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ φ).domRestrict₁₂
        (degreeLT k (m + 1)) (degreeLT k (m + 1))))).map (degreeLT k (m + 1)).subtype ↔
      (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), φ (f * g) = 0)) ∧
    Module.finrank k ↥((LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ φ).domRestrict₁₂
        (degreeLT k (m + 1)) (degreeLT k (m + 1))))).map (degreeLT k (m + 1)).subtype) =
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ φ).domRestrict₁₂
        (degreeLT k (m + 1)) (degreeLT k (m + 1))))) := by
  refine ⟨fun f => ?_, ?_⟩
  · simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v.2, fun g hg => ?_⟩
      have := LinearMap.congr_fun hv ⟨g, hg⟩
      simpa only [LinearMap.domRestrict₁₂_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
        LinearMap.zero_apply] using this
    · rintro ⟨hf, h⟩
      refine ⟨⟨f, hf⟩, ?_, rfl⟩
      ext g
      simpa only [LinearMap.domRestrict₁₂_apply, LinearMap.compr₂_apply, LinearMap.mul_apply',
        LinearMap.zero_apply] using h g g.2
  · exact (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm

/-- Every `ψ' ∈ (F²)^⊥` whose Hankel kernel is not larger than that of `ψ₀` kills `w P_{2m−ρ}`. -/
theorem annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank_aux_one {k : Type*} [Field k] (n m ρ : ℕ) (hn : 6 ≤ n)
    (hm : m = 2 * n - 4) (hρ : ρ ≤ m)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hnc : ¬ ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F)
    (ψ₀ : k[X] →ₗ[k] k) (h₀ : ∀ f ∈ F * F, ψ₀ f = 0)
    (hmax : ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) →
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) ≤ Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))))
    (w : k[X]) (hw : w ≠ 0)
    (hk : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₀ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z)
    (ψ' : k[X] →ₗ[k] k) (h' : ∀ f ∈ F * F, ψ' f = 0)
    (hle : Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ')).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) ≤
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1)))))) :
    ∀ z ∈ degreeLT k (2 * m + 1 - ρ), ψ' (w * z) = 0 := by
  obtain ⟨hK₀, hd₀⟩ := annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank_aux_ker m ψ₀
  obtain ⟨hK', hd'⟩ := annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank_aux_ker m ψ'
  set K₀ := (LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ ψ₀).domRestrict₁₂
        (degreeLT k (m + 1)) (degreeLT k (m + 1))))).map (degreeLT k (m + 1)).subtype
  set K' := (LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ ψ').domRestrict₁₂
        (degreeLT k (m + 1)) (degreeLT k (m + 1))))).map (degreeLT k (m + 1)).subtype
  -- dim K₀ = m + 1 - ρ
  have hK₀eq : K₀ = (degreeLT k (m + 1 - ρ)).map (LinearMap.mulLeft k w) := by
    ext f
    rw [hK₀, hk]
    simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  have hdK₀ : Module.finrank k K₀ = m + 1 - ρ := by
    rw [hK₀eq, ← (Submodule.equivMapOfInjective _ (mul_right_injective₀ hw) _).finrank_eq,
      annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank_aux_finrank_degreeLT]
  have hmx := hmax ψ' h'
  have hdK' : Module.finrank k K' = m + 1 - ρ := by omega
  have hne : K' ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hdK'
    omega
  obtain ⟨w', hw', -, hkw', hvan⟩ :=
    sylvester_hankel_kernel ψ' m ρ K' hK' hne (by omega)
  have hk' : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ' (f * g) = 0) ↔
      ∃ z ∈ degreeLT k (m + 1 - ρ), f = w' * z := fun f => by rw [← hK', hkw']
  have hdep := hankel_ker_generators_dependent_of_not_two_by_three_configuration n m ρ hn hm hρ F hF hdim hnc ψ₀ ψ' h₀ h' w w' hw hw' hk hk'
  rw [LinearIndependent.pair_iff] at hdep
  push Not at hdep
  obtain ⟨s, t, hst, hnz⟩ := hdep
  have hs : s ≠ 0 := by
    intro hs0
    rw [hs0, zero_smul, zero_add] at hst
    have ht := hnz hs0
    exact hw' ((smul_eq_zero.1 hst).resolve_left ht)
  have hwe : w = w' * C (-(t / s)) := by
    have : s • w = -(t • w') := eq_neg_of_add_eq_zero_left hst
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul] at this
    calc w = C s⁻¹ * (C s * w) := by rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hs, C_1, one_mul]
      _ = C s⁻¹ * (-(C t * w')) := by rw [this]
      _ = w' * C (-(t / s)) := by rw [div_eq_mul_inv, map_neg, map_mul]; ring
  intro z hz
  rw [hwe, mul_assoc]
  apply hvan
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ hz

/-- Step 3: if `ψ₀ ∈ (F²)^⊥` has maximal Hankel rank `ρ` with kernel `w·P_{m−ρ}`, then every
`ψ ∈ (F²)^⊥` vanishes on `w·P_{2m−ρ}` (uses `sylvester_hankel_kernel`, `finite_setOf_hankel_ker_finrank_lt_along_line`, `hankel_ker_generators_dependent_of_not_two_by_three_configuration`). -/
theorem annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank {k : Type*} [Field k] [Infinite k] (n m ρ : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4)
    (hρ : ρ ≤ m)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hnc : ¬ ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F)
    (ψ₀ : k[X] →ₗ[k] k) (h₀ : ∀ f ∈ F * F, ψ₀ f = 0)
    (hmax : ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) →
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) ≤ Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))))
    (w : k[X]) (hw : w ≠ 0)
    (hk : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₀ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z) :
    ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) →
      ∀ z ∈ degreeLT k (2 * m + 1 - ρ), ψ (w * z) = 0 := by
  intro ψ hψ z hz
  have hfin := finite_setOf_hankel_ker_finrank_lt_along_line m ψ₀ ψ
  have hinf := hfin.infinite_compl
  obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := hinf.nontrivial
  have hgood : ∀ t : k, ¬ (Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) <
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀ + t • ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1)))))) →
      (ψ₀ + t • ψ) (w * z) = 0 := by
    intro t ht
    rw [not_lt] at ht
    have hψt : ∀ f ∈ F * F, (ψ₀ + t • ψ) f = 0 := by
      intro f hf
      simp [h₀ f hf, hψ f hf]
    exact annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank_aux_one n m ρ hn hm hρ F hF hdim hnc ψ₀ h₀ hmax w hw hk
      (ψ₀ + t • ψ) hψt ht z hz
  have e₁ := hgood t₁ ht₁
  have e₂ := hgood t₂ ht₂
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at e₁ e₂
  have : (t₁ - t₂) * ψ (w * z) = 0 := by linear_combination e₁ - e₂
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] [Infinite k] (n m ρ : ℕ) (hn : 6 ≤ n) (hm : m = 2 * n - 4)
    (hρ : ρ ≤ m)
    (F : Submodule k k[X]) (hF : F ≤ degreeLT k (m + 1)) (hdim : Module.finrank k F = n)
    (hnc : ¬ ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F)
    (ψ₀ : k[X] →ₗ[k] k) (h₀ : ∀ f ∈ F * F, ψ₀ f = 0)
    (hmax : ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) →
      Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ₀)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))) ≤ Module.finrank k ↥(LinearMap.ker ((((LinearMap.mul k k[X]).compr₂ (ψ)).domRestrict₁₂ (degreeLT k (m + 1)) (degreeLT k (m + 1))))))
    (w : k[X]) (hw : w ≠ 0)
    (hk : ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ₀ (f * g) = 0) ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z) :
    ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) →
      ∀ z ∈ degreeLT k (2 * m + 1 - ρ), ψ (w * z) = 0 :=
  DiazModulus.annihilator_sq_vanishes_on_mul_degreeLT_of_max_hankel_rank n m ρ hn hm hρ F hF hdim hnc ψ₀ h₀ hmax w hw hk
