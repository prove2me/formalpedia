-- Prove2me | solution 1 for DiazModulus.reflect_comp_add_const_image_fixed_scheme
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:28:25.936039+00:00
-- url     : https://prove2.me/submissions/4cc6db03-4ba2-4cf9-9a72-398e137e73fa

import Mathlib
import Theorems.hex_d0.hex_a9.Thm_DiazModulus_reflect_comp_add_const_mul
import Theorems.hex_54.hex_11.Thm_DiazModulus_reflect_comp_add_const_inverse_on_degree_le

open Polynomial

namespace DiazModulus

theorem reflect_comp_add_const_image_fixed_scheme_aux_memP {k : Type*} [Field k] (m : ℕ) (f : k[X]) :
    f ∈ degreeLT k (m + 1) ↔ f.natDegree ≤ m := by
  rw [mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h n hn => h n (by exact_mod_cast hn), fun h n hn => h n (by exact_mod_cast hn)⟩

/-- `T_a f = reflect a (f(X + t))` as a linear map. -/
noncomputable def reflect_comp_add_const_image_fixed_scheme_aux_T {k : Type*} [Field k] (a : ℕ) (t : k) :
    k[X] →ₗ[k] k[X] where
  toFun f := Polynomial.reflect a (f.comp (X + C t))
  map_add' f g := by rw [add_comp, reflect_add]
  map_smul' c f := by
    simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply, reflect_C_mul]

/-- `S_a g = (reflect a g)(X − t)` as a linear map. -/
noncomputable def reflect_comp_add_const_image_fixed_scheme_aux_S {k : Type*} [Field k] (a : ℕ) (t : k) :
    k[X] →ₗ[k] k[X] where
  toFun g := (Polynomial.reflect a g).comp (X - C t)
  map_add' f g := by rw [reflect_add, add_comp]
  map_smul' c f := by
    simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply, reflect_C_mul]

/-- Transport of the Step 1–3 output `Q(F, w, ρ)` to `Q(T_m F, T_ρ w, ρ)`; if `w(t) ≠ 0` then
`T_ρ w` has exact degree `ρ` (no root at infinity). -/
theorem reflect_comp_add_const_image_fixed_scheme {k : Type*} [Field k] (m ρ : ℕ) (t : k) (F F' : Submodule k k[X]) (w : k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hQ : (w ≠ 0 ∧ (w).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F) ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z))
    (ht : w.eval t ≠ 0) :
    ((Polynomial.reflect ρ (w.comp (X + C t))) ≠ 0 ∧ ((Polynomial.reflect ρ (w.comp (X + C t)))).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), (Polynomial.reflect ρ (w.comp (X + C t))) * z ∈ F' * F') ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F' * F', ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = (Polynomial.reflect ρ (w.comp (X + C t))) * z) ∧
    (Polynomial.reflect ρ (w.comp (X + C t))).natDegree = ρ := by
  obtain ⟨_hw0, hwdeg, hρm, hwz, ψ, hψ, hker⟩ := hQ
  have hρle : ρ ≤ m := by omega
  have memP := reflect_comp_add_const_image_fixed_scheme_aux_memP (k := k)
  have hdeg : ∀ f ∈ F, f.natDegree ≤ m := fun f hf => (memP m f).1 (hF hf)
  -- `T_{2m}` sends `F * F` into `F' * F'`
  have hTFF : ∀ h ∈ F * F, Polynomial.reflect (2 * m) (h.comp (X + C t)) ∈ F' * F' := by
    intro h hh
    have : F * F ≤ (F' * F').comap (reflect_comp_add_const_image_fixed_scheme_aux_T (2 * m) t) := by
      refine Submodule.mul_le.2 fun f hf g hg => ?_
      rw [Submodule.mem_comap]
      change Polynomial.reflect (2 * m) ((f * g).comp (X + C t)) ∈ F' * F'
      rw [two_mul, reflect_comp_add_const_mul t m m f g (hdeg f hf) (hdeg g hg)]
      exact Submodule.mul_mem_mul ((hF' _).2 ⟨f, hf, rfl⟩) ((hF' _).2 ⟨g, hg, rfl⟩)
    exact this hh
  -- `S_{2m}` sends `F' * F'` into `F * F`
  have hSFF : F' * F' ≤ (F * F).comap (reflect_comp_add_const_image_fixed_scheme_aux_S (2 * m) t) := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨f, hf, rfl⟩ := (hF' a).1 ha
    obtain ⟨g, hg, rfl⟩ := (hF' b).1 hb
    have hf' := hdeg f hf
    have hg' := hdeg g hg
    rw [Submodule.mem_comap, ← reflect_comp_add_const_mul t m m f g hf' hg', ← two_mul]
    change (Polynomial.reflect (2 * m) (Polynomial.reflect (2 * m)
      ((f * g).comp (X + C t)))).comp (X - C t) ∈ F * F
    rw [((reflect_comp_add_const_inverse_on_degree_le t (2 * m)).1 (f * g) (natDegree_mul_le.trans (by omega))).2]
    exact Submodule.mul_mem_mul hf hg
  -- key identity: `ψ (S_{2m} (T_m f₀ * T_m g₀)) = ψ (f₀ g₀)`
  have hkey : ∀ f0 g0 : k[X], f0.natDegree ≤ m → g0.natDegree ≤ m →
      ψ (reflect_comp_add_const_image_fixed_scheme_aux_S (2 * m) t (Polynomial.reflect m (f0.comp (X + C t)) *
        Polynomial.reflect m (g0.comp (X + C t)))) = ψ (f0 * g0) := by
    intro f0 g0 hf0 hg0
    rw [← reflect_comp_add_const_mul t m m f0 g0 hf0 hg0, ← two_mul]
    change ψ ((Polynomial.reflect (2 * m) (Polynomial.reflect (2 * m)
      ((f0 * g0).comp (X + C t)))).comp (X - C t)) = _
    rw [((reflect_comp_add_const_inverse_on_degree_le t (2 * m)).1 (f0 * g0) (natDegree_mul_le.trans (by omega))).2]
  have hw'deg : (Polynomial.reflect ρ (w.comp (X + C t))).natDegree ≤ ρ :=
    ((reflect_comp_add_const_inverse_on_degree_le t ρ).1 w hwdeg).1
  have hcoeff : (Polynomial.reflect ρ (w.comp (X + C t))).coeff ρ ≠ 0 := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_comp]
    simpa using ht
  have e1 : m + 1 - ρ = (m - ρ) + 1 := by omega
  have e2 : 2 * m + 1 - ρ = (2 * m - ρ) + 1 := by omega
  refine ⟨⟨fun h => hcoeff (by rw [h, coeff_zero]), hw'deg, hρm, ?_, ?_⟩,
    natDegree_eq_of_le_of_coeff_ne_zero hw'deg hcoeff⟩
  · intro z hz
    rw [e2, memP] at hz
    obtain ⟨z0, hz0, rfl⟩ : ∃ z0 : k[X], z0.natDegree ≤ 2 * m - ρ ∧
        Polynomial.reflect (2 * m - ρ) (z0.comp (X + C t)) = z :=
      ⟨_, ((reflect_comp_add_const_inverse_on_degree_le t (2 * m - ρ)).2 z hz).1, ((reflect_comp_add_const_inverse_on_degree_le t (2 * m - ρ)).2 z hz).2⟩
    rw [← reflect_comp_add_const_mul t ρ (2 * m - ρ) w z0 hwdeg hz0, show ρ + (2 * m - ρ) = 2 * m by omega]
    exact hTFF _ (hwz z0 (by rw [e2, memP]; exact hz0))
  · refine ⟨ψ.comp (reflect_comp_add_const_image_fixed_scheme_aux_S (2 * m) t), fun f hf => ?_, fun f => ?_⟩
    · rw [LinearMap.comp_apply]
      exact hψ _ (hSFF hf)
    constructor
    · rintro ⟨hfP, hfg⟩
      rw [memP] at hfP
      obtain ⟨f0, hf0, rfl⟩ : ∃ f0 : k[X], f0.natDegree ≤ m ∧
          Polynomial.reflect m (f0.comp (X + C t)) = f :=
        ⟨_, ((reflect_comp_add_const_inverse_on_degree_le t m).2 f hfP).1, ((reflect_comp_add_const_inverse_on_degree_le t m).2 f hfP).2⟩
      have hk : f0 ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f0 * g) = 0 := by
        refine ⟨(memP m f0).2 hf0, fun g0 hg0 => ?_⟩
        rw [memP] at hg0
        rw [← hkey f0 g0 hf0 hg0]
        exact hfg _ ((memP m _).2 ((reflect_comp_add_const_inverse_on_degree_le t m).1 g0 hg0).1)
      obtain ⟨z0, hz0, hf0eq⟩ := (hker f0).1 hk
      rw [e1, memP] at hz0
      refine ⟨Polynomial.reflect (m - ρ) (z0.comp (X + C t)), ?_, ?_⟩
      · rw [e1, memP]
        exact ((reflect_comp_add_const_inverse_on_degree_le t (m - ρ)).1 z0 hz0).1
      · rw [hf0eq, ← reflect_comp_add_const_mul t ρ (m - ρ) w z0 hwdeg hz0, Nat.add_sub_cancel' hρle]
    · rintro ⟨z, hz, rfl⟩
      rw [e1, memP] at hz
      obtain ⟨z0, hz0, rfl⟩ : ∃ z0 : k[X], z0.natDegree ≤ m - ρ ∧
          Polynomial.reflect (m - ρ) (z0.comp (X + C t)) = z :=
        ⟨_, ((reflect_comp_add_const_inverse_on_degree_le t (m - ρ)).2 z hz).1, ((reflect_comp_add_const_inverse_on_degree_le t (m - ρ)).2 z hz).2⟩
      rw [← reflect_comp_add_const_mul t ρ (m - ρ) w z0 hwdeg hz0, Nat.add_sub_cancel' hρle]
      have hwz0 : (w * z0).natDegree ≤ m := natDegree_mul_le.trans (by omega)
      have hk := (hker (w * z0)).2 ⟨z0, by rw [e1, memP]; exact hz0, rfl⟩
      refine ⟨(memP m _).2 ((reflect_comp_add_const_inverse_on_degree_le t m).1 _ hwz0).1, fun g hg => ?_⟩
      rw [memP] at hg
      obtain ⟨g0, hg0, rfl⟩ : ∃ g0 : k[X], g0.natDegree ≤ m ∧
          Polynomial.reflect m (g0.comp (X + C t)) = g :=
        ⟨_, ((reflect_comp_add_const_inverse_on_degree_le t m).2 g hg).1, ((reflect_comp_add_const_inverse_on_degree_le t m).2 g hg).2⟩
      rw [LinearMap.comp_apply, hkey _ _ hwz0 hg0]
      exact hk.2 g0 ((memP m g0).2 hg0)

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m ρ : ℕ) (t : k) (F F' : Submodule k k[X]) (w : k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hQ : (w ≠ 0 ∧ (w).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), w * z ∈ F * F) ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F * F, ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z))
    (ht : w.eval t ≠ 0) :
    ((Polynomial.reflect ρ (w.comp (X + C t))) ≠ 0 ∧ ((Polynomial.reflect ρ (w.comp (X + C t)))).natDegree ≤ ρ ∧ ρ + 2 ≤ m ∧
      (∀ z ∈ degreeLT k (2 * m + 1 - ρ), (Polynomial.reflect ρ (w.comp (X + C t))) * z ∈ F' * F') ∧
      ∃ ψ : k[X] →ₗ[k] k, (∀ f ∈ F' * F', ψ f = 0) ∧
        ∀ f : k[X], (f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0) ↔
          ∃ z ∈ degreeLT k (m + 1 - ρ), f = (Polynomial.reflect ρ (w.comp (X + C t))) * z) ∧
    (Polynomial.reflect ρ (w.comp (X + C t))).natDegree = ρ :=
  DiazModulus.reflect_comp_add_const_image_fixed_scheme m ρ t F F' w hF hF' hQ ht
