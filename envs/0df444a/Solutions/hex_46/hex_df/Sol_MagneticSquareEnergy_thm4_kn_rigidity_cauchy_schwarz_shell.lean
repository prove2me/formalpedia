-- Prove2me | solution 1 for MagneticSquareEnergy.thm4_kn_rigidity_cauchy_schwarz_shell
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:35:36.926384+00:00
-- url     : https://prove2.me/submissions/0daec6cc-84c7-4c50-91ca-39779632041d

import Definitions.hex_13.hex_55.Def_MagneticSquareEnergyCore_8QER27

open MagneticSquareEnergy MagneticSquareEnergy.ZQuat

theorem solution (n sp sm : Int)
    (hsum : sp + sm = n * (n - 1)) (hsm : sm = n - 1) :
    sp = (n - 1) * (n - 1) ∧ (n - 1) * sm = sp := by
  have h1 : sp = (n - 1) * (n - 1) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one] at hsum ⊢
    omega
  exact ⟨h1, by rw [hsm, h1]⟩
