-- Prove2me | solution 1 for QuantumWassersteinQEC.fidelity_wasserstein_inversion_all_d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:52:35.614655+00:00
-- url     : https://prove2.me/submissions/697e5f41-aa82-4566-916c-833c48e35367

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution (d : Int) (hd : 3 ≤ d) :
    let lhs : QuadInt 2 := ⟨d * (d - 1), 0⟩
    let b   : QuadInt 2 := ⟨d - 2, 1⟩
    let diff := QuadInt.sub lhs (QuadInt.mul b b)
    diff = QuadInt.scale (d - 2) ⟨3, -2⟩ ∧ QuadInt.isPos diff := by
  have heq :
      QuadInt.sub (⟨d * (d - 1), 0⟩ : QuadInt 2) (QuadInt.mul ⟨d - 2, 1⟩ ⟨d - 2, 1⟩) =
      QuadInt.scale (d - 2) ⟨3, -2⟩ := by
    simp only [QuadInt.sub, QuadInt.mul, QuadInt.scale, QuadInt.mk.injEq]
    constructor
    · have h1 : d * (d - 1) = d * d - d := by rw [Int.mul_sub, Int.mul_one]
      have h2 : (d - 2) * (d - 2) = d * d - 4 * d + 4 := by
        simp only [Int.sub_mul, Int.mul_sub]
        omega
      omega
    · omega
  refine ⟨heq, ?_⟩
  rw [heq]
  simp only [QuadInt.scale, QuadInt.isPos]
  refine Or.inr (Or.inr (Or.inl ⟨by omega, by omega, ?_⟩))
  -- Need ((d - 2) * 3)^2 > 2 * ((d - 2) * (-2))^2, i.e., 9*(d-2)^2 > 8*(d-2)^2
  have hm : 0 < (d - 2) * (d - 2) := Int.mul_pos (by omega) (by omega)
  have hL : ((d - 2) * 3) * ((d - 2) * 3) = 9 * ((d - 2) * (d - 2)) := by grind
  have hR : 2 * ((d - 2) * (-2)) * ((d - 2) * (-2)) = 8 * ((d - 2) * (d - 2)) := by grind
  rw [hL, hR]
  omega
