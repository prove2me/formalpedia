-- Prove2me | solution 1 for DiazModulus.reflect_comp_add_const_image_base_point_free_of_natDegree
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T13:28:23.19835+00:00
-- url     : https://prove2.me/submissions/67363ec4-b47e-46aa-9563-a092926cfeef

import Mathlib
import Theorems.hex_54.hex_11.Thm_DiazModulus_reflect_comp_add_const_inverse_on_degree_le

open Polynomial

namespace DiazModulus

theorem reflect_comp_add_const_image_base_point_free_of_natDegree_aux_memP {k : Type*} [Field k] (m : ℕ) (f : k[X]) :
    f ∈ degreeLT k (m + 1) ↔ f.natDegree ≤ m := by
  rw [mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero, natDegree_le_iff_coeff_eq_zero]
  exact ⟨fun h n hn => h n (by exact_mod_cast hn), fun h n hn => h n (by exact_mod_cast hn)⟩

theorem reflect_comp_add_const_image_base_point_free_of_natDegree_aux_deg {k : Type*} [Field k] (t : k) (m : ℕ) (f : k[X])
    (hf : f.natDegree ≤ m) : (f.comp (X + C t)).natDegree ≤ m := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]; exact hf

/-- `eval x (T_m f) ≠ 0` for `x ≠ 0` when `f (t + x⁻¹) ≠ 0`. -/
theorem reflect_comp_add_const_image_base_point_free_of_natDegree_aux_eval_ne {k : Type*} [Field k] (t : k) (m : ℕ) (f : k[X])
    (hf : f.natDegree ≤ m) (x : k) (hx : x ≠ 0) (hfx : f.eval (x⁻¹ + t) ≠ 0) :
    (Polynomial.reflect m (f.comp (X + C t))).eval x ≠ 0 := by
  let _ : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reflect_eq_zero_iff (RingHom.id k) x⁻¹ m (f.comp (X + C t))
    (reflect_comp_add_const_image_base_point_free_of_natDegree_aux_deg t m f hf)
  have hinv : (⅟(x⁻¹) : k) = x := by rw [invOf_eq_inv, inv_inv]
  rw [hinv] at h
  intro h0
  apply hfx
  have := h.1 h0
  simpa [eval₂_eq_eval_map, eval_comp] using this

/-- `T_m` preserves "degree `m`" (no common zero in `k`, an element of exact degree `m`). -/
theorem reflect_comp_add_const_image_base_point_free_of_natDegree {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hb : ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = m)) :
    ((∀ x : k, ∃ f ∈ F', f.eval x ≠ 0) ∧ ∃ f ∈ F', f.natDegree = m) := by
  have hdeg : ∀ f ∈ F, f.natDegree ≤ m := fun f hf =>
    (reflect_comp_add_const_image_base_point_free_of_natDegree_aux_memP m f).1 (hF hf)
  -- an element of exact degree `m` which is nonzero
  have hex : ∃ f ∈ F, f.natDegree = m ∧ f ≠ 0 := by
    obtain ⟨f, hf, hfm⟩ := hb.2
    by_cases h0 : f = 0
    · obtain ⟨g, hg, hg0⟩ := hb.1 0
      have hm : m = 0 := by rw [← hfm, h0, natDegree_zero]
      refine ⟨g, hg, ?_, ?_⟩
      · have := hdeg g hg; omega
      · rintro rfl; simp at hg0
    · exact ⟨f, hf, hfm, h0⟩
  refine ⟨fun x => ?_, ?_⟩
  · by_cases hx : x = 0
    · subst hx
      obtain ⟨f, hf, hfm, hf0⟩ := hex
      refine ⟨_, (hF' _).2 ⟨f, hf, rfl⟩, ?_⟩
      rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
      have hnd : (f.comp (X + C t)).natDegree = m := by
        rw [natDegree_comp, natDegree_X_add_C, mul_one, hfm]
      have hlc : (f.comp (X + C t)).leadingCoeff = f.leadingCoeff := by
        rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; exact one_ne_zero)]
        simp
      rw [← hnd]
      change (f.comp (X + C t)).leadingCoeff ≠ 0
      rw [hlc]
      exact leadingCoeff_ne_zero.2 hf0
    · obtain ⟨f, hf, hfx⟩ := hb.1 (x⁻¹ + t)
      exact ⟨_, (hF' _).2 ⟨f, hf, rfl⟩,
        reflect_comp_add_const_image_base_point_free_of_natDegree_aux_eval_ne t m f (hdeg f hf) x hx hfx⟩
  · obtain ⟨f, hf, hft⟩ := hb.1 t
    refine ⟨_, (hF' _).2 ⟨f, hf, rfl⟩, ?_⟩
    apply natDegree_eq_of_le_of_coeff_ne_zero ((reflect_comp_add_const_inverse_on_degree_le t m).1 f (hdeg f hf)).1
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_comp]
    simpa using hft

end DiazModulus

open Polynomial in
open DiazModulus in
theorem solution {k : Type*} [Field k] (m : ℕ) (t : k) (F F' : Submodule k k[X])
    (hF : F ≤ degreeLT k (m + 1)) (hF' : ∀ g : k[X], g ∈ F' ↔ ∃ f ∈ F, g = Polynomial.reflect m (f.comp (X + C t)))
    (hb : ((∀ x : k, ∃ f ∈ F, f.eval x ≠ 0) ∧ ∃ f ∈ F, f.natDegree = m)) :
    ((∀ x : k, ∃ f ∈ F', f.eval x ≠ 0) ∧ ∃ f ∈ F', f.natDegree = m) :=
  DiazModulus.reflect_comp_add_const_image_base_point_free_of_natDegree m t F F' hF hF' hb
