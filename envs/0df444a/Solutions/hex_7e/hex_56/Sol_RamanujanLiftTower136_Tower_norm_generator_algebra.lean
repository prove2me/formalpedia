-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.norm_generator_algebra
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:58:41.52671+00:00
-- url     : https://prove2.me/submissions/16444a6d-ca3c-472c-baeb-59047349ef66

import Definitions.hex_64.hex_61.Def_RamanujanLiftTower136_Tower_Construction

namespace RamanujanLiftTower136.Tower.SG136

theorem scalar_eq (y : F) : scalar y = ⟨y, 0, 0, 0⟩ := by
  apply QuaternionAlgebra.ext <;> simp [scalar]

theorem conj_eq (x : D) : conjugate x = scalar (trd x) - x := by
  rw [scalar_eq]
  apply QuaternionAlgebra.ext <;> simp only [conjugate, trd, QuaternionAlgebra.re_sub,
    QuaternionAlgebra.imI_sub, QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imK_sub] <;> ring

theorem mul_conj (x : D) : x * conjugate x = scalar (nrd x) := by
  rw [scalar_eq]
  apply QuaternionAlgebra.ext <;> simp only [conjugate, nrd, QuaternionAlgebra.re_mul,
    QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul] <;> ring

theorem phi_smul (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (c : ℚ_[2]) (hc : c ≠ 0) (t : ℤ_[2]) :
    phi (c • g) t = phi g t := by
  unfold phi
  congr 1
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [show c * g 0 0 * (t : ℚ_[2]) + c * g 0 1 / 2 = c * (g 0 0 * (t : ℚ_[2]) + g 0 1 / 2) by ring,
    show 2 * (c * g 1 0) * (t : ℚ_[2]) + c * g 1 1 = c * (2 * g 1 0 * (t : ℚ_[2]) + g 1 1) by ring,
    mul_div_mul_left _ _ hc]

theorem embed_neg (y : F) : embedDyadic (-y) = -embedDyadic y := by
  simp [embedDyadic]; ring

theorem psi_neg (x : D) : psi (-x) = -psi x := by
  simp only [psi, QuaternionAlgebra.re_neg, QuaternionAlgebra.imI_neg, QuaternionAlgebra.imJ_neg,
    QuaternionAlgebra.imK_neg, embed_neg, neg_smul]
  abel

theorem conj_neg (x : D) : conjugate (-x) = -conjugate x := by
  apply QuaternionAlgebra.ext <;> simp [conjugate]

theorem neighbor_sign (x : D) (t : ℤ_[2]) :
    phi (psi (conjugate (-x))) t = phi (psi (conjugate x)) t := by
  rw [conj_neg, psi_neg, show -psi (conjugate x) = (-1 : ℚ_[2]) • psi (conjugate x) by simp]
  exact phi_smul _ _ (by norm_num) t

theorem unit_sq (u : F) (h : u ^ 2 = 1) : u = 1 ∨ u = -1 := by
    have : (u - 1) * (u + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1

end RamanujanLiftTower136.Tower.SG136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ x : D, conjugate x = scalar (trd x) - x) ∧
    (∀ x : D, x * conjugate x = scalar (nrd x)) ∧
    (∀ (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) (c : ℚ_[2]), c ≠ 0 → ∀ t : ℤ_[2], phi (c • g) t = phi g t) ∧
    (∀ (x : D) (t : ℤ_[2]), phi (psi (conjugate (-x))) t = phi (psi (conjugate x)) t) ∧
    (∀ u : F, u ^ 2 = 1 → u = 1 ∨ u = -1) :=
  ⟨RamanujanLiftTower136.Tower.SG136.conj_eq, RamanujanLiftTower136.Tower.SG136.mul_conj,
    RamanujanLiftTower136.Tower.SG136.phi_smul, RamanujanLiftTower136.Tower.SG136.neighbor_sign,
    RamanujanLiftTower136.Tower.SG136.unit_sq⟩
