-- Prove2me | solution 1 for FiniteEnergyPlane.exists_pos_le_abs_sub_period
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-12T17:10:23.146983+00:00
-- url     : https://prove2.me/submissions/28a3e659-975f-4ab5-9d80-38cf35fd3b52

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_59.hex_61.Thm_FiniteEnergyPlane_exists_reebOrbit_families_finite



namespace FiniteEnergyPlane

/-- Gap between periods. Let `H` be a strictly star-shaped level on which every periodic Reeb orbit
of period at most `C` is nondegenerate. Then there is `γ > 0` such that any two periodic Reeb orbits
of period at most `C` either have the same period or periods differing by at least `γ`. -/
theorem exists_pos_le_abs_sub_period_aux {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (C : ℝ) (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) :
    ∃ γ > 0, ∀ Q Q' : ReebOrbit H, Q.T ≤ C → Q'.T ≤ C → Q.T ≠ Q'.T → γ ≤ |Q.T - Q'.T| := by
  classical
  obtain ⟨N, Qf, δ, -, -, hcov, -⟩ := exists_reebOrbit_families_finite H hH C hQ
  let P : Finset ℝ := Finset.univ.image fun i => (Qf i).T
  have hP : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.T ∈ P := fun Q hQC => by
    obtain ⟨i, hi, -⟩ := hcov Q hQC
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  let D : Finset ℝ := ((P ×ˢ P).filter (fun p => p.1 ≠ p.2)).image (fun p => |p.1 - p.2|)
  have hDpos : ∀ x ∈ D, 0 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hp).2)
  have hmem : ∀ Q Q' : ReebOrbit H, Q.T ≤ C → Q'.T ≤ C → Q.T ≠ Q'.T → |Q.T - Q'.T| ∈ D :=
    fun Q Q' hQC hQ'C hne => Finset.mem_image.2 ⟨(Q.T, Q'.T),
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hP Q hQC, hP Q' hQ'C⟩, hne⟩, rfl⟩
  by_cases hD : D.Nonempty
  · exact ⟨D.min' hD, hDpos _ (D.min'_mem hD), fun Q Q' hQC hQ'C hne =>
      D.min'_le _ (hmem Q Q' hQC hQ'C hne)⟩
  · exact ⟨1, one_pos, fun Q Q' hQC hQ'C hne => absurd ⟨_, hmem Q Q' hQC hQ'C hne⟩ hD⟩

end FiniteEnergyPlane

open FiniteEnergyPlane

theorem solution {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (C : ℝ) (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate) :
    ∃ γ > 0, ∀ Q Q' : ReebOrbit H, Q.T ≤ C → Q'.T ≤ C → Q.T ≠ Q'.T → γ ≤ |Q.T - Q'.T| :=
  exists_pos_le_abs_sub_period_aux H hH C hQ
