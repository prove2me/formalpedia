-- Prove2me | solution 1 for QuantumCRNT.T15_L2_EP_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:37:33.868595+00:00
-- url     : https://prove2.me/submissions/af6fa4ee-b6c9-4f29-9331-0694e4919c1f

theorem solution (G Om g : Int) :
    (2 * g - G) * (2 * g - G) - 64 * (Om * Om) =
    4 * (g * g) - 4 * (g * G) + G * G - 64 * (Om * Om) := by
  simp only [Int.sub_mul, Int.mul_sub]
  have h1 : 2 * g * (2 * g) = 4 * (g * g) := by ac_rfl
  have h2 : 2 * g * G = 2 * (g * G) := by ac_rfl
  have h3 : G * (2 * g) = 2 * (g * G) := by ac_rfl
  rw [h1, h2, h3]
  omega
