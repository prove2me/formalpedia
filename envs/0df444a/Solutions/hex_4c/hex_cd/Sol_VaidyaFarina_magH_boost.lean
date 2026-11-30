-- Prove2me | solution 1 for VaidyaFarina.magH_boost
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T02:29:25.701358+00:00
-- url     : https://prove2.me/submissions/4735cbb7-166d-493d-9d3f-e67cd9ff5272

import Mathlib
import Definitions.hex_60.hex_e3.Def_vf_defs

open VaidyaFarina

theorem solution (A : Type*) [Ring A] [Algebra ℂ A] (m hbar : ℂ) (vel : Fin 3 → A) (v : Fin 3 → ℂ) :
    VaidyaFarina.magH m hbar (fun i => vel i - algebraMap ℂ A (v i)) =
      VaidyaFarina.magH m hbar vel := by
  classical

  -- The commutator is unchanged by subtracting central elements.
  have hterm (j k : Fin 3) :
      (vel j - algebraMap ℂ A (v j)) * (vel k - algebraMap ℂ A (v k)) -
        (vel k - algebraMap ℂ A (v k)) * (vel j - algebraMap ℂ A (v j))
      = vel j * vel k - vel k * vel j := by
    let cj : A := algebraMap ℂ A (v j)
    let ck : A := algebraMap ℂ A (v k)
    change (vel j - cj) * (vel k - ck) - (vel k - ck) * (vel j - cj) =
      vel j * vel k - vel k * vel j

    -- Images of the base field are central.
    have hcj : ∀ x : A, cj * x = x * cj := by
      intro x
      dsimp [cj]
      rw [Algebra.algebraMap_eq_smul_one]
      rw [smul_mul_assoc, mul_smul_comm]
      simp

    have hck : ∀ x : A, ck * x = x * ck := by
      intro x
      dsimp [ck]
      rw [Algebra.algebraMap_eq_smul_one]
      rw [smul_mul_assoc, mul_smul_comm]
      simp

    calc
      (vel j - cj) * (vel k - ck) - (vel k - ck) * (vel j - cj)
          = vel j * vel k - vel j * ck - cj * vel k + cj * ck -
              (vel k * vel j - vel k * cj - ck * vel j + ck * cj) := by
            noncomm_ring
      _ = vel j * vel k - vel k * vel j := by
            rw [hcj (vel k), hcj ck, hck (vel j)]
            noncomm_ring

  funext i
  simp only [VaidyaFarina.magH]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  dsimp
  rw [hterm j k]
