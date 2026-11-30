-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.conjugation_integral_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:55.43652+00:00
-- url     : https://prove2.me/submissions/a2f84978-423a-4684-b057-1ca7a984388f

import Definitions.hex_0d.hex_4f.Def_RamanujanLiftTower136_Tower_Arithmetic

namespace RamanujanLiftTower136.Tower.CJ136
open Classical QuadraticAlgebra Matrix

lemma F_inv_nat (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma omega_eq : omega = ⟨1/2, 1/2⟩ := by
  unfold omega r; rw [div_eq_mul_inv]
  have := F_inv_nat 2 (by norm_num); push_cast at this; rw [this]
  ext <;> simp

lemma fc_eq (m : Fin 8 → ℤ) : fromCoordinates m =
   ⟨⟨m 0 + m 1/2 + 5*m 4/4 + 11*m 5/4 - 17*m 7/4, m 1/2 + m 4/4 + 3*m 5/4 - m 6/2 - m 7/4⟩,
    ⟨5*m 2/2 + 11*m 3/2 + m 6/2 + m 7/4, m 2/2 + 3*m 3/2 + m 7/4⟩,
    ⟨5*m 4/4 + 11*m 5/4 + 17*m 7/12, m 4/4 + 3*m 5/4 + m 6/6 + m 7/12⟩,
    ⟨m 6/6 + m 7/12, m 7/12⟩⟩ := by
  have h6 : (1/6 : F) = ⟨1/6, 0⟩ := by
    have := F_inv_nat 6 (by norm_num); push_cast at this; rw [one_div, this]
  have h2 : (1/2 : F) = ⟨1/2, 0⟩ := by
    have := F_inv_nat 2 (by norm_num); push_cast at this; rw [one_div, this]
  simp only [fromCoordinates, Fin.sum_univ_eight, integerBasis, eta, omega_eq, qu, qv, h6, h2,
    scalar, r, qi, qj, qk]
  ext <;> simp <;> ring



def Cmat : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 2, 4, 1, -8;
     0, 1, 0, 0, 1, 3, -2, -1;
     0, 0, -1, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0, 0, 0;
     0, 0, 0, 0, -1, 0, 0, 0;
     0, 0, 0, 0, 0, -1, 0, 0;
     0, 0, 0, 0, 0, 0, -1, 0;
     0, 0, 0, 0, 0, 0, 0, -1]

theorem conj_fc (m : Fin 8 → ℤ) :
    conjugate (fromCoordinates m) = fromCoordinates (Cmat *ᵥ m) := by
  rw [fc_eq, fc_eq]
  simp only [conjugate, Cmat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ring

theorem Cmat_sq : Cmat * Cmat = 1 := by
  unfold Cmat; decide

theorem conj_trd (x : D) : conjugate x = scalar (trd x) - x := by
  simp only [conjugate, scalar, trd, QuaternionAlgebra.algebraMap_eq]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp <;> ring

theorem mul_conj (x : D) : x * conjugate x = scalar (nrd x) := by
  simp only [conjugate, scalar, nrd, QuaternionAlgebra.algebraMap_eq]
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul] <;> ring

end RamanujanLiftTower136.Tower.CJ136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∃ C : Matrix (Fin 8) (Fin 8) ℤ, C = !![1, 0, 0, 0, 2, 4, 1, -8;
          0, 1, 0, 0, 1, 3, -2, -1;
          0, 0, -1, 0, 0, 0, 0, 0;
          0, 0, 0, -1, 0, 0, 0, 0;
          0, 0, 0, 0, -1, 0, 0, 0;
          0, 0, 0, 0, 0, -1, 0, 0;
          0, 0, 0, 0, 0, 0, -1, 0;
          0, 0, 0, 0, 0, 0, 0, -1] ∧
      (∀ m : Fin 8 → ℤ, conjugate (fromCoordinates m) = fromCoordinates (Matrix.mulVec C m)) ∧
      C * C = 1 ∧
      (∀ x : D, conjugate x = scalar (trd x) - x) ∧
      (∀ x : D, x * conjugate x = scalar (nrd x)) :=
  ⟨RamanujanLiftTower136.Tower.CJ136.Cmat, rfl, RamanujanLiftTower136.Tower.CJ136.conj_fc,
    RamanujanLiftTower136.Tower.CJ136.Cmat_sq, RamanujanLiftTower136.Tower.CJ136.conj_trd,
    RamanujanLiftTower136.Tower.CJ136.mul_conj⟩
