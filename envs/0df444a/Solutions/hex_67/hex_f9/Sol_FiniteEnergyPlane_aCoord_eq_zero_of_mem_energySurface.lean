-- Prove2me | solution 1 for FiniteEnergyPlane.aCoord_eq_zero_of_mem_energySurface
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T20:53:57.770387+00:00
-- url     : https://prove2.me/submissions/97df7829-1325-4670-85d9-2359cd2bdfae

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting



namespace FiniteEnergyPlane

theorem aCoord_eq_zero_of_mem_energySurface_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : H x = 1) : aCoord H x = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := hH.2.2 0 hx
    simp at this
  obtain ⟨r, ⟨hr0, hr1⟩, hru⟩ := hH.2.1 x hx0
  have e1 : ∃ r : ℝ, 0 < r ∧ H (r • x) = 1 := ⟨r, hr0, hr1⟩
  have h1 : scaleToS H x = 1 := by
    unfold scaleToS
    rw [dif_pos e1]
    have := hru _ (Classical.choose_spec e1)
    have h1' := hru 1 ⟨one_pos, by rw [one_smul]; exact hx⟩
    rw [this, h1']
  unfold aCoord; rw [h1, Real.log_one]; simp

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (x : V n) (hx : H x = 1) : aCoord H x = 0 :=
  aCoord_eq_zero_of_mem_energySurface_aux H hH x hx
