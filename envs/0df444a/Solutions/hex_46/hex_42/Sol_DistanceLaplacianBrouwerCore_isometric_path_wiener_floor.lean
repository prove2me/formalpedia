-- Prove2me | solution 1 for DistanceLaplacianBrouwerCore.isometric_path_wiener_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:02:29.39061+00:00
-- url     : https://prove2.me/submissions/26727cfe-7102-4f24-b697-4e1b0808b034

import Definitions.hex_5c.hex_c9.Def_DistanceLaplacianBrouwerCore_9JRBJD

open DistanceLaplacianBrouwerCore

theorem solution (D m_out : Nat) :
    4 * (D + 1 + m_out) * (D * D) ≤ 4 * (D * (D + 1) * (D + 2)) + 6 * m_out * (D * D) := by
  have h1 : 4 * (D + 1) * (D * D) ≤ 4 * (D * (D + 1) * (D + 2)) := by
    have hcore : (D + 1) * (D * D) ≤ D * (D + 1) * (D + 2) := by
      calc (D + 1) * (D * D) = D * (D + 1) * D := by
            rw [Nat.mul_left_comm (D + 1) D D, ← Nat.mul_assoc]
        _ ≤ D * (D + 1) * (D + 2) := Nat.mul_le_mul_left _ (by omega)
    calc 4 * (D + 1) * (D * D) = 4 * ((D + 1) * (D * D)) := Nat.mul_assoc _ _ _
      _ ≤ 4 * (D * (D + 1) * (D + 2)) := Nat.mul_le_mul_left 4 hcore
  have h2 : 4 * m_out * (D * D) ≤ 6 * m_out * (D * D) := by
    calc 4 * m_out * (D * D) = 4 * (m_out * (D * D)) := Nat.mul_assoc _ _ _
      _ ≤ 6 * (m_out * (D * D)) := Nat.mul_le_mul_right _ (by omega)
      _ = 6 * m_out * (D * D) := (Nat.mul_assoc _ _ _).symm
  have hsplit : 4 * (D + 1 + m_out) * (D * D) = 4 * (D + 1) * (D * D) + 4 * m_out * (D * D) := by
    simp only [Nat.mul_add, Nat.add_mul]
  rw [hsplit]
  exact Nat.add_le_add h1 h2
