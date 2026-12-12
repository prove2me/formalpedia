-- Prove2me | solution 1 for NonAbelianSidonDichotomy.dic_spsidon_bound_and_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:17:09.658953+00:00
-- url     : https://prove2.me/submissions/e33dede0-65f7-463c-8f06-788cf9274ca4

import Mathlib
import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {H : Type} (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) :
    (∀ (A : H × Bool → Prop), IsSPSidon (dicGenOps Hops z hz2) A →
      (∀ u1 u2, A (u1, false) → A (u2, false) → u1 = u2) ∧
      (∀ v1 v2, A (v1, true) → A (v2, true) → v1 = v2)) ∧
    (∀ h : H, Hops.mul h h ≠ Hops.one → Hops.mul h h ≠ z →
      IsSPSidon (dicGenOps Hops z hz2) (fun p => p = (h, false) ∨ p = (Hops.one, true))) := by
  let inst : CommGroup H :=
    { mul := Hops.mul, one := Hops.one, inv := Hops.inv
      mul_assoc := Hops.mul_assoc, one_mul := Hops.one_mul, mul_one := Hops.mul_one
      inv_mul_cancel := Hops.inv_mul, mul_comm := Hops.mul_comm }
  have em : ∀ x y : H, Hops.mul x y = x * y := fun _ _ => rfl
  have ei : ∀ x : H, Hops.inv x = x⁻¹ := fun _ => rfl
  have e1 : Hops.one = (1 : H) := rfl
  have hzz : z * z = 1 := hz2
  have hzi : z⁻¹ = z := by rw [inv_eq_iff_mul_eq_one]; exact hzz
  refine ⟨fun A hA => ⟨?_, ?_⟩, ?_⟩
  · intro u1 u2 h1 h2
    have := hA (u1, false) (u2, false) (u2, false) (u1, false) h1 h2 h2 h1
      (by simp [dicGenOps, em, mul_comm])
    simpa using this.1
  · intro v1 v2 h1 h2
    have := hA (v1, true) (v1, true) (v2, true) (v2, true) h1 h1 h2 h2
      (by simp [dicGenOps, em, ei])
    simpa using this.1
  · intro h h1 h2
    simp only [em, e1] at h1 h2
    rintro ⟨a, ba⟩ ⟨b, bb⟩ ⟨c, bc⟩ ⟨d, bd⟩ ha hb hc hd hh
    simp only [Prod.mk.injEq] at ha hb hc hd
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [dicGenOps, em, ei, e1] at hh ⊢
    · exact h2 hh
    · exact h1 (eq_inv_iff_mul_eq_one.mp hh)
    · exact h1 (inv_eq_iff_mul_eq_one.mp hh)
    · exact h2 hh.symm
