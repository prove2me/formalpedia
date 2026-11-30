-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.exists_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:53:16.67691+00:00
-- url     : https://prove2.me/submissions/643d304b-3aad-472a-b84d-0db681100a00

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_9b.hex_3d.Thm_GlobalTheory_EvenLatIwasawa_hform_add_right
import Theorems.hex_10.hex_30.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_right
import Theorems.hex_d0.hex_f8.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_left
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_EvenLatIwasawa_exists_generator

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
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a)
    (hB : ∀ a b : A, ∃ u ∈ R, ∃ v ∈ R, ∃ r ∈ R, ∃ r' ∈ R, a = r * (u * a + v * b) ∧ b = r' * (u * a + v * b))
    (hfg : L.FG) (hfull : ∀ v, ∃ c : Aˣ, c.1 • v ∈ L)
    (hmax : ∀ x, hform σ J x x = 0 → (∀ v ∈ L, hform σ J x v ∈ R) → x ∈ L)
    {x y : Fin n → A} (hxx : hform σ J x x = 0) (hxy : hform σ J x y = 1) :
    ∃ s : Aˣ, s.1 • x ∈ L ∧ ∃ y ∈ L, hform σ J (s.1 • x) y = 1 := by
  let φ : (Fin n → A) →ₗ[R] A :=
    { toFun := hform σ J x, map_add' := hform_add_right x, map_smul' := fun c v => hform_smul_right c.1 x v }
  obtain ⟨s, ⟨w, hw, hws⟩, hs⟩ := exists_generator hB (hfg.map φ)
  obtain ⟨c, hc⟩ := hfull y
  obtain ⟨r, -, hr⟩ := hs _ ⟨_, hc, rfl⟩
  have hu : IsUnit s := by
    have : c.1 = r * s := by rw [← hr]; change _ = hform σ J x _; rw [hform_smul_right, hxy, mul_one]
    exact isUnit_of_mul_isUnit_right (this ▸ c.isUnit)
  obtain ⟨s, rfl⟩ := hu
  have e : ∀ v, hform σ J ((Units.map σ.toMonoidHom s⁻¹).1 • x) v = (s⁻¹).1 * φ v := fun v => by
    rw [hform_smul_left]; exact congrArg (· * _) (hσ _)
  refine ⟨Units.map σ.toMonoidHom s⁻¹, hmax _ (by rw [hform_smul_left, hform_smul_right, hxx]; simp) fun v hv => ?_,
    w, hw, by rw [e, hws, Units.inv_mul]⟩
  obtain ⟨r, hr, h⟩ := hs _ ⟨v, hv, rfl⟩
  rw [e, h, mul_comm r, Units.inv_mul_cancel_left]
  exact hr
end GlobalTheory.EvenLatIwasawa
