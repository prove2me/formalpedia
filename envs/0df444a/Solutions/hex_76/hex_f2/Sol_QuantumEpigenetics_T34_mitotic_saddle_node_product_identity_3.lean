-- Prove2me | solution 3 for QuantumEpigenetics.T34_mitotic_saddle_node_product_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:07:19.219963+00:00
-- url     : https://prove2.me/submissions/89c5d7af-4e15-460e-9c7b-89271b1a3a86

theorem solution (p p0 D : Int) (hsym : p + p0 = D) :
    p * p0 = (D - p) * (D - p0) := by
  have h1 : D - p = p0 := by omega
  have h2 : D - p0 = p := by omega
  rw [h1, h2, Int.mul_comm]
