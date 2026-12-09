-- Prove2me | solution 1 for DiazModulus.finrank_reflect_comp_add_const_image_eq
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:28:17.57324+00:00
-- url     : https://prove2.me/submissions/20e36012-1c4d-465e-8d85-fc0b2841300e

import Mathlib
import Theorems.hex_54.hex_11.Thm_DiazModulus_reflect_comp_add_const_inverse_on_degree_le

open Polynomial

namespace DiazModulus

theorem finrank_reflect_comp_add_const_image_eq_aux_memP {k : Type*} [Field k] (m : ℕ) (f : k[X]) :
    f ∈ degreeLT k (m + 1) ↔ f.natDegree ≤ m := by
  rw [mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h n hn => h n (by exact_mod_cast hn), fun h n hn => h n (by exact_mod_cast hn)⟩

/-- `T_m` as a linear map. -/
noncomputable def finrank_reflect_comp_add_const_image_eq_aux_T {k : Type*} [Field k] (m : ℕ) (t : k) :
    k[X] →ₗ[k] k[X] where
  toFun f := Polynomial.reflect m (f.comp (X + C t))
  map_add' f g := by rw [add_comp, reflect_add]
  map_smul' c f := by
    simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply, reflect_C_mul]

theorem finrank_reflect_comp_add_const_image_eq_aux_T_inj {k : Type*} [Field k] (m : ℕ) (t : k) :
    Function.Injective (finrank_reflect_comp_add_const_image_eq_aux_T (k := k) m t) := by
  intro f g h
  have h' : Polynomial.reflect m (f.comp (X + C t)) = Polynomial.reflect m (g.comp (X + C t)) := h
  have := congrArg (fun p => (Polynomial.reflect m p).comp (X - C t)) h'
  simp only [reflect_reflect, comp_assoc] at this
  simpa using this

/-- `F' = T_m F` lies in `P_m` and has the dimension of `F`. -/
theorem finrank_reflect_comp_add_const_image_eq {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t))) :
    F' ≤ degreeLT k (m + 1) ∧ Module.finrank k F' = Module.finrank k F := by
  have hmap : F' = F.map (finrank_reflect_comp_add_const_image_eq_aux_T m t) := by
    ext g
    rw [hF', Submodule.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, rfl⟩
  refine ⟨?_, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := (hF' g).1 hg
    rw [finrank_reflect_comp_add_const_image_eq_aux_memP]
    have := hF hf
    rw [finrank_reflect_comp_add_const_image_eq_aux_memP] at this
    exact ((reflect_comp_add_const_inverse_on_degree_le t m).1 f this).1
  · rw [hmap]
    exact LinearEquiv.finrank_eq
      (Submodule.equivMapOfInjective _ (finrank_reflect_comp_add_const_image_eq_aux_T_inj m t) F).symm
end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t))) :
    F' ≤ degreeLT k (m + 1) ∧ Module.finrank k F' = Module.finrank k F :=
  DiazModulus.finrank_reflect_comp_add_const_image_eq m t F F' hF hF'
