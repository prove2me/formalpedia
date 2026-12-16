-- Prove2me | solution 1 for RadoSquare.lower_coloring
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-16T01:41:59.035723+00:00
-- url     : https://prove2.me/submissions/f6068457-59a2-4922-86dd-e64bc51958c1

import Mathlib

/- Alexander Richard Towell, The Perfect Square Law for Distinct-Variable Rado
Numbers, v3, Theorem 3, pp. 3–4, https://doi.org/10.5281/zenodo.20636185
(CC BY 4.0). Lean formalization with OpenAI Codex assistance, December 2026. -/
theorem solution (b : ℕ) (hb : 4 ≤ b) :
    let c : ℕ → Bool := fun i => if b ∣ i then false else true
    ¬ ∃ x y z : ℕ, x ∈ Set.Ico 1 (b ^ 2) ∧ y ∈ Set.Ico 1 (b ^ 2) ∧
      z ∈ Set.Ico 1 (b ^ 2) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      x + b * y = b * z ∧ c x = c y ∧ c y = c z := by
  intro c
  rintro ⟨x, y, z, hx, _, _, _, _, _, h, hxy, hyz⟩
  have dx : b ∣ x := by
    apply (Nat.dvd_add_iff_left (dvd_mul_right b y)).2
    rw [h]
    exact dvd_mul_right b z
  have cx : c x = false := if_pos dx
  have cy : c y = false := hxy.symm.trans cx
  have cz : c z = false := hyz.symm.trans cy
  have dy : b ∣ y := by simpa [c] using cy
  have dz : b ∣ z := by simpa [c] using cz
  have dx2 : b ^ 2 ∣ x := by
    rw [sq]
    apply (Nat.dvd_add_iff_left (mul_dvd_mul (dvd_refl b) dy)).2
    rw [h]
    exact mul_dvd_mul (dvd_refl b) dz
  exact (not_le.mpr hx.2) (Nat.le_of_dvd hx.1 dx2)
