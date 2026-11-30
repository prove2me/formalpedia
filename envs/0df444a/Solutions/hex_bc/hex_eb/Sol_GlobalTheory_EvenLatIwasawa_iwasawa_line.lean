-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.iwasawa_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:07:03.311255+00:00
-- url     : https://prove2.me/submissions/331f2811-0185-4fc9-9c52-c0a88a256f08

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_10.hex_30.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_right
import Theorems.hex_d0.hex_f8.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_left
import Theorems.hex_af.hex_08.Thm_GlobalTheory_EvenLatIwasawa_hform_unitary
import Theorems.hex_7f.hex_93.Thm_GlobalTheory_EvenLatIwasawa_exists_trans
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_EvenLatIwasawa_exists_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
variable {R : Subring A} {L : Submodule R (Fin n → A)}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (hR : ∀ a ∈ R, σ a ∈ R)
    (hB : ∀ a b : A, ∃ u ∈ R, ∃ v ∈ R, ∃ r ∈ R, ∃ r' ∈ R, a = r * (u * a + v * b) ∧ b = r' * (u * a + v * b))
    (hQ : ∀ p ∈ R, ∀ q ∈ R, ∃ s ∈ R, ∃ t ∈ R, ∃ d ∈ R, ∃ d' ∈ R, (s + t * p) * d = 1 ∧ (s * q + t) * d' = 1)
    (hS : ∀ c ∈ R, ∃ e ∈ R, ∃ d ∈ R, e * e = e ∧ e * c * d = e ∧
      ∀ m ∈ R, ∀ m' ∈ R, m * m' = 1 → ∀ a ∈ R, ∃ d' ∈ R, (m + (1 - e) * c * a) * d' = 1)
    (hL : ∀ u ∈ L, ∀ v ∈ L, hform σ J u v ∈ R) (hE : ∀ u ∈ L, ∃ b ∈ R, hform σ J u u = b + σ b)
    (hfg : L.FG) (hfull : ∀ v, ∃ c : Aˣ, c.1 • v ∈ L)
    (hmax : ∀ x, hform σ J x x = 0 → (∀ v ∈ L, hform σ J x v ∈ R) → x ∈ L)
    {x y : Fin n → A} (hxx : hform σ J x x = 0) (hxy : hform σ J x y = 1) {g : GL (Fin n) A} (hg : g ∈ UJ σ J) :
    ∃ k ∈ UJ σ J ⊓ stabGL L, ∃ t : Aˣ, (g * k⁻¹).1 *ᵥ x = t.1 • x := by
  obtain ⟨s, hs, w, hw, e⟩ := exists_scale hσ hB hfg hfull hmax hxx hxy
  have hxx' : hform σ J ((g⁻¹).1 *ᵥ x) ((g⁻¹).1 *ᵥ x) = 0 := by rw [hform_unitary (inv_mem hg), hxx]
  obtain ⟨s', hs', w', hw', e'⟩ := exists_scale hσ hB hfg hfull hmax hxx' (by rw [hform_unitary (inv_mem hg), hxy])
  obtain ⟨k, hk, h⟩ := exists_trans hσ hJ hR hQ hS hL hE hs hs' hw hw'
    (by rw [hform_smul_left, hform_smul_right, hxx]; simp) (by rw [hform_smul_left, hform_smul_right, hxx']; simp) e e'
  refine ⟨k⁻¹, inv_mem hk, s⁻¹ * s', ?_⟩
  have : k.1 *ᵥ x = (s⁻¹ * s').1 • (g⁻¹).1 *ᵥ x := by
    rw [Units.val_mul, mul_smul, ← h, Matrix.mulVec_smul, smul_smul, Units.inv_mul, one_smul]
  rw [inv_inv, Units.val_mul, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Units.mul_inv,
    Matrix.one_mulVec]
end GlobalTheory.EvenLatIwasawa
