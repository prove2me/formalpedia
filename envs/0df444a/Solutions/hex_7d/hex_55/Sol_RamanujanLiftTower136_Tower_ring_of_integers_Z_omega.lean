-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.ring_of_integers_Z_omega
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:18:24.893267+00:00
-- url     : https://prove2.me/submissions/e197b975-7f3c-4426-9dd2-8ca899c3c825

import Definitions.hex_cc.hex_41.Def_RLT136_LibA

namespace RamanujanLiftTower136.Tower.RO136
open RamanujanLiftTower136.Tower

theorem lin_eq (a b : ℤ) : (((a : OF) + (b : OF) * omegaO : OF) : F) = (a : F) + (b : F) * omega := by
  push_cast; rfl

theorem integral_iff (z : F) : IsIntegral ℤ z ↔ ∃ a b : ℤ, z = (a : F) + (b : F) * omega := by
  constructor
  · intro h
    let w : OF := ⟨z, h⟩
    refine ⟨cu w, cv w, ?_⟩
    have := congrArg (fun x : OF => (x : F)) (OF_eq_lin w)
    rw [lin_eq] at this
    exact this
  · rintro ⟨a, b, rfl⟩
    rw [← lin_eq]
    exact NumberField.RingOfIntegers.isIntegral_coe _

theorem omega_sq : omega ^ 2 = omega + 4 := by
  rw [omega_eq']; ext <;> simp [pow_two, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat] <;> norm_num

theorem unique_coords (a b a' b' : ℤ) (h : (a : F) + (b : F) * omega = (a' : F) + (b' : F) * omega) :
    a = a' ∧ b = b' := by
  rw [omega_eq'] at h
  have h1 := congrArg QuadraticAlgebra.re h
  have h2 := congrArg QuadraticAlgebra.im h
  simp at h1 h2
  subst h2
  have ha : (a : ℚ) = a' := by linarith
  exact ⟨by exact_mod_cast ha, rfl⟩

end RamanujanLiftTower136.Tower.RO136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ z : F, IsIntegral ℤ z ↔ ∃ a b : ℤ, z = (a : F) + (b : F) * omega) ∧
    omega ^ 2 = omega + 4 ∧
    (∀ a b a' b' : ℤ, (a : F) + (b : F) * omega = (a' : F) + (b' : F) * omega → a = a' ∧ b = b') :=
  ⟨RamanujanLiftTower136.Tower.RO136.integral_iff, RamanujanLiftTower136.Tower.RO136.omega_sq,
    RamanujanLiftTower136.Tower.RO136.unique_coords⟩
