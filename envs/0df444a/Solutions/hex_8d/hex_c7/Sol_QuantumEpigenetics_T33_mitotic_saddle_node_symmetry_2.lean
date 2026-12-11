-- Prove2me | solution 2 for QuantumEpigenetics.T33_mitotic_saddle_node_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:07:02.185064+00:00
-- url     : https://prove2.me/submissions/01b1cbb5-37ed-4644-8367-7b0d9e93cd47

theorem solution (d q : Int) :
    let D := d * (2 - q)
    let p_num := d - q
    let p0_num := (1 - q) * (d - q) + q * (2 - q)
    p_num + p0_num = D := by
  dsimp only
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]
  have h1 : q * d = d * q := Int.mul_comm q d
  have h2 : d * 2 = 2 * d := Int.mul_comm d 2
  have h3 : q * 2 = 2 * q := Int.mul_comm q 2
  rw [h1, h2, h3]
  omega
