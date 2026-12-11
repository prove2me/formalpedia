-- Prove2me | solution 2 for UnitaryMultFiniteFree.thm07_n2_unitary_super_stam
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:15:25.21266+00:00
-- url     : https://prove2.me/submissions/89c4295d-f79a-4614-9413-3d700db0d86b

theorem solution (D cA cB : Int) :
    2 * (D * D - cA * cB)
    = 2 * cB * (D - cA) + 2 * cA * (D - cB) + 2 * (D - cA) * (D - cB) := by
  have h1 : (D - cA) * (D - cB) = D * D - D * cB - cA * D + cA * cB := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  have h2 : cB * (D - cA) = cB * D - cB * cA := Int.mul_sub cB D cA
  have h3 : cA * (D - cB) = cA * D - cA * cB := Int.mul_sub cA D cB
  have h4 : cB * D = D * cB := Int.mul_comm cB D
  have h5 : cB * cA = cA * cB := Int.mul_comm cB cA
  have ha : 2 * cB * (D - cA) = 2 * (cB * (D - cA)) := Int.mul_assoc 2 cB (D - cA)
  have hb : 2 * cA * (D - cB) = 2 * (cA * (D - cB)) := Int.mul_assoc 2 cA (D - cB)
  have hc : 2 * (D - cA) * (D - cB) = 2 * ((D - cA) * (D - cB)) := Int.mul_assoc 2 (D - cA) (D - cB)
  rw [ha, hb, hc, h1, h2, h3, h4, h5]
  omega
