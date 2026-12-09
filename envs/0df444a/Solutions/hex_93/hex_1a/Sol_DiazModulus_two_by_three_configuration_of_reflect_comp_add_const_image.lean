-- Prove2me | solution 1 for DiazModulus.two_by_three_configuration_of_reflect_comp_add_const_image
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:28:34.53315+00:00
-- url     : https://prove2.me/submissions/bb3c5c9a-3a1d-4556-9bff-325ba5cbb7c2

import Mathlib
import Theorems.hex_d0.hex_a9.Thm_DiazModulus_reflect_comp_add_const_mul
import Theorems.hex_54.hex_11.Thm_DiazModulus_reflect_comp_add_const_inverse_on_degree_le

open Polynomial

namespace DiazModulus

theorem two_by_three_configuration_of_reflect_comp_add_const_image_aux_memP {k : Type*} [Field k] (m : ℕ) (f : k[X]) :
    f ∈ degreeLT k (m + 1) ↔ f.natDegree ≤ m := by
  rw [mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h n hn => h n (by exact_mod_cast hn), fun h n hn => h n (by exact_mod_cast hn)⟩

/-- `S_a g = (reflect a g)(X − t)` as a linear map. -/
noncomputable def two_by_three_configuration_of_reflect_comp_add_const_image_aux_S {k : Type*} [Field k] (a : ℕ) (t : k) :
    k[X] →ₗ[k] k[X] where
  toFun g := (Polynomial.reflect a g).comp (X - C t)
  map_add' f g := by rw [reflect_add, add_comp]
  map_smul' c f := by
    simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply, reflect_C_mul]

theorem two_by_three_configuration_of_reflect_comp_add_const_image_aux_S_ker {k : Type*} [Field k] (a : ℕ) (t : k) :
    LinearMap.ker (two_by_three_configuration_of_reflect_comp_add_const_image_aux_S (k := k) a t) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  intro f g h
  have h' : (Polynomial.reflect a f).comp (X - C t) = (Polynomial.reflect a g).comp (X - C t) := h
  have := congrArg (fun p => Polynomial.reflect a (p.comp (X + C t))) h'
  simp only [comp_assoc] at this
  simpa using this

theorem two_by_three_configuration_of_reflect_comp_add_const_image_aux_T_inj {k : Type*} [Field k] (m : ℕ) (t : k) (f g : k[X])
    (h : Polynomial.reflect m (f.comp (X + C t)) = Polynomial.reflect m (g.comp (X + C t))) :
    f = g := by
  have := congrArg (fun p => (Polynomial.reflect m p).comp (X - C t)) h
  simp only [reflect_reflect, comp_assoc] at this
  simpa using this

/-- A configuration in `T_m F` pulls back to one in `F`. -/
theorem two_by_three_configuration_of_reflect_comp_add_const_image {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hc : ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F') :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hc
  -- every element of `F'` has degree ≤ m
  have hdegF' : ∀ g ∈ F', g.natDegree ≤ m := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := (hF' g).1 hg
    have := (two_by_three_configuration_of_reflect_comp_add_const_image_aux_memP m f).1 (hF hf)
    exact ((reflect_comp_add_const_inverse_on_degree_le t m).1 f this).1
  have hsum : ∀ i j, (x i).natDegree + (y j).natDegree ≤ m := by
    intro i j
    rw [← natDegree_mul (hx.ne_zero i) (hy.ne_zero j)]
    exact hdegF' _ (hxy i j)
  set a := max (x 0).natDegree (x 1).natDegree with ha
  have hxa : ∀ i, (x i).natDegree ≤ a := by
    intro i; fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hyb : ∀ j, (y j).natDegree ≤ m - a := by
    intro j
    have h0 := hsum 0 j
    have h1 := hsum 1 j
    omega
  have ham : a ≤ m := by
    have h0 := hsum 0 0
    have h1 := hsum 1 0
    omega
  refine ⟨(two_by_three_configuration_of_reflect_comp_add_const_image_aux_S a t) ∘ x, (two_by_three_configuration_of_reflect_comp_add_const_image_aux_S (m - a) t) ∘ y,
    hx.map' _ (two_by_three_configuration_of_reflect_comp_add_const_image_aux_S_ker a t), hy.map' _ (two_by_three_configuration_of_reflect_comp_add_const_image_aux_S_ker (m - a) t),
    fun i j => ?_⟩
  obtain ⟨f, hf, hfeq⟩ := (hF' _).1 (hxy i j)
  have hxi := (reflect_comp_add_const_inverse_on_degree_le t a).2 (x i) (hxa i)
  have hyj := (reflect_comp_add_const_inverse_on_degree_le t (m - a)).2 (y j) (hyb j)
  have hmul := reflect_comp_add_const_mul t a (m - a) _ _ hxi.1 hyj.1
  rw [hxi.2, hyj.2, Nat.add_sub_cancel' ham] at hmul
  have : (two_by_three_configuration_of_reflect_comp_add_const_image_aux_S a t (x i)) * (two_by_three_configuration_of_reflect_comp_add_const_image_aux_S (m - a) t (y j)) = f :=
    two_by_three_configuration_of_reflect_comp_add_const_image_aux_T_inj m t _ _ (hmul.trans hfeq)
  simpa [Function.comp] using this ▸ hf

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hc : ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F') :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F :=
  DiazModulus.two_by_three_configuration_of_reflect_comp_add_const_image m t F F' hF hF' hc
