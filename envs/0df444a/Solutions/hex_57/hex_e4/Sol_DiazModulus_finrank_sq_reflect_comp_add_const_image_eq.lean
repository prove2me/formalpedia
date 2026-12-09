-- Prove2me | solution 1 for DiazModulus.finrank_sq_reflect_comp_add_const_image_eq
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:28:20.350427+00:00
-- url     : https://prove2.me/submissions/5b445304-d355-4e9c-aa2a-c2f93551b78a

import Mathlib
import Theorems.hex_d0.hex_a9.Thm_DiazModulus_reflect_comp_add_const_mul

open Polynomial

namespace DiazModulus

theorem finrank_sq_reflect_comp_add_const_image_eq_aux_memP {k : Type*} [Field k] (m : ℕ) (f : k[X]) :
    f ∈ degreeLT k (m + 1) ↔ f.natDegree ≤ m := by
  rw [mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h n hn => h n (by exact_mod_cast hn), fun h n hn => h n (by exact_mod_cast hn)⟩

/-- `T_m` as a linear map. -/
noncomputable def finrank_sq_reflect_comp_add_const_image_eq_aux_T {k : Type*} [Field k] (m : ℕ) (t : k) :
    k[X] →ₗ[k] k[X] where
  toFun f := Polynomial.reflect m (f.comp (X + C t))
  map_add' f g := by rw [add_comp, reflect_add]
  map_smul' c f := by
    simp only [smul_eq_C_mul, mul_comp, C_comp, RingHom.id_apply, reflect_C_mul]

theorem finrank_sq_reflect_comp_add_const_image_eq_aux_T_inj {k : Type*} [Field k] (m : ℕ) (t : k) :
    Function.Injective (finrank_sq_reflect_comp_add_const_image_eq_aux_T (k := k) m t) := by
  intro f g h
  have h' : Polynomial.reflect m (f.comp (X + C t)) = Polynomial.reflect m (g.comp (X + C t)) := h
  have := congrArg (fun p => (Polynomial.reflect m p).comp (X - C t)) h'
  simp only [reflect_reflect, comp_assoc] at this
  simpa using this

/-- `dim (T_m F)² = dim F²` (indeed `(T_m F)² = T_{2m}(F²)`). -/
theorem finrank_sq_reflect_comp_add_const_image_eq {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t))) :
    Module.finrank k ↥(F' * F') = Module.finrank k ↥(F * F) := by
  have hdeg : ∀ f ∈ F, f.natDegree ≤ m := fun f hf =>
    (finrank_sq_reflect_comp_add_const_image_eq_aux_memP m f).1 (hF hf)
  have hmul : ∀ f ∈ F, ∀ g ∈ F, finrank_sq_reflect_comp_add_const_image_eq_aux_T (m + m) t (f * g) =
      Polynomial.reflect m (f.comp (X + C t)) * Polynomial.reflect m (g.comp (X + C t)) :=
    fun f hf g hg => reflect_comp_add_const_mul t m m f g (hdeg f hf) (hdeg g hg)
  have heq : F' * F' = (F * F).map (finrank_sq_reflect_comp_add_const_image_eq_aux_T (m + m) t) := by
    apply le_antisymm
    · refine Submodule.mul_le.2 fun a ha b hb => ?_
      obtain ⟨f, hf, rfl⟩ := (hF' a).1 ha
      obtain ⟨g, hg, rfl⟩ := (hF' b).1 hb
      rw [← hmul f hf g hg]
      exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hf hg)
    · rw [Submodule.map_le_iff_le_comap]
      refine Submodule.mul_le.2 fun f hf g hg => ?_
      rw [Submodule.mem_comap, hmul f hf g hg]
      exact Submodule.mul_mem_mul ((hF' _).2 ⟨f, hf, rfl⟩) ((hF' _).2 ⟨g, hg, rfl⟩)
  rw [heq]
  exact LinearEquiv.finrank_eq
    (Submodule.equivMapOfInjective _ (finrank_sq_reflect_comp_add_const_image_eq_aux_T_inj (m + m) t) (F * F)).symm

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t))) :
    Module.finrank k ↥(F' * F') = Module.finrank k ↥(F * F) :=
  DiazModulus.finrank_sq_reflect_comp_add_const_image_eq m t F F' hF hF'
