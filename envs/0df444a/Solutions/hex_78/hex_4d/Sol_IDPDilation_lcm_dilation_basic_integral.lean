-- Prove2me | solution 1 for IDPDilation.lcm_dilation_basic_integral
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:36:08.157409+00:00
-- url     : https://prove2.me/submissions/3c466d9d-a47a-4a23-ab6b-863bff9e5c02

import Theorems.hex_a0.hex_d1.Thm_IDPDilation_cramer_denominator_bound

open Matrix

theorem solution {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (b : Fin m → ℤ) (r : Fin k → Fin m) (c : Fin k → Fin n)
    (hk : k ≤ m) (hdet : (A.submatrix r c).det ≠ 0) (x : Fin k → ℚ)
    (hx : ∀ i, ∑ j, (A (r i) (c j) : ℚ) * x j = b (r i)) :
    ∀ j, ∃ z : ℤ,
      (((Finset.Icc 1 ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊).lcm id : ℕ) : ℚ) * x j = z := by
  obtain ⟨d, hd1, hdle, z, hz⟩ :=
    IDPDilation.cramer_denominator_bound A Δ hA b r c hk hdet x hx
  set L := ⌊(Real.sqrt m * (max Δ 1 : ℕ)) ^ m⌋₊
  have hdL : d ≤ L := Nat.le_floor hdle
  have hdvd : d ∣ (Finset.Icc 1 L).lcm id :=
    Finset.dvd_lcm (s := Finset.Icc 1 L) (f := id) (Finset.mem_Icc.mpr ⟨hd1, hdL⟩)
  obtain ⟨q, hq⟩ := hdvd
  intro j
  refine ⟨(q : ℤ) * z j, ?_⟩
  rw [hq]
  push_cast
  rw [mul_comm (d : ℚ), mul_assoc, hz j]
