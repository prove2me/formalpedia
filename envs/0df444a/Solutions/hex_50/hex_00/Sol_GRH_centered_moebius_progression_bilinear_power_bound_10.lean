-- Prove2me | solution 10 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-26T18:14:23.462248+00:00
-- url     : https://prove2.me/submissions/80e8564c-aade-41c2-8c59-396707978cc1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_ca.hex_a2.Thm_GRH_centered_moebius_square_block_control
import Theorems.hex_58.hex_38.Thm_GRH_centered_moebius_bound_iff_square_residue_bias_of_riemannHypothesis
import Theorems.hex_52.hex_d4.Thm_MasulloRH_riemannHypothesis_of_cofinal_negative_theta_gram
import Theorems.hex_40.hex_0e.Thm_MasulloRH_cofinal_theta_gram_negative_direction
import Theorems.hex_fb.hex_1f.Thm_GRH_moebius_residue_bias_of_primitive_zero_free_band
import Theorems.hex_6e.hex_67.Thm_GRH_dirichlet_band_nonzero_iff_cofinal_finite_grids
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_43.hex_20.Thm_GRH_dirichlet_grid_of_period_cover
import Theorems.hex_45.hex_58.Thm_GRH_dirichlet_grid_of_weighted_prefix_cover
import Theorems.hex_e2.hex_43.Thm_GRH_weighted_prefix_first_and_third_grids
import Theorems.hex_ae.hex_3c.Thm_GRH_character_moment_first_and_covered_grids
import Theorems.hex_1b.hex_1d.Thm_GRH_weighted_energy_first_and_covered_grids
import Theorems.hex_73.hex_f4.Thm_GRH_primitive_dirichlet_grids_outside_weighted_energy

private theorem certified_grid
    (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (h : ℕ) : ∃ m : ℕ, GRH.DirichletGrid.Passes ψ
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1) m := by
  have hpos : (0:ℝ) ≤ (0.8749570698:ℝ)-1/2 := by norm_num
  let a := 1/2+((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)
  have hleft : (1/2:ℝ) ≤ a := le_add_of_nonneg_right (div_nonneg hpos (by positivity))
  have hright : a ≤ (0.8749570698:ℝ) := by
    have hdiv := div_le_self hpos (show 1 ≤ (h:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) h])
    dsimp [a]
    linarith
  by_cases hg : GRH.DirichletPeriod.Covers d a ((h:ℝ)+1)
  · exact GRH.dirichlet_grid_of_period_cover d ψ hψ a _ _ hleft hright
      (by norm_num) (by positivity) hg
  by_cases hc : (h=0 ∧ (d ∣ 24 ∨ d ∣ 36 ∨ d ∣ 42 ∨ d ∣ 60)) ∨ (h=2 ∧ d ∣ 6)
  · exact GRH.weighted_prefix_first_and_third_grids d ψ hψ h hc
  by_cases hw : GRH.DirichletPrefix.Covers d a (0.8749570698:ℝ) ((h:ℝ)+1)
  · exact GRH.dirichlet_grid_of_weighted_prefix_cover d ψ hψ a _ _ hleft hright
      (by norm_num) (by positivity) hw
  by_cases hnew : h=0 ∧ (d ∣ 66 ∨ d ∣ 78)
  · exact GRH.character_moment_first_and_covered_grids d ψ hψ h (Or.inl hnew)
  by_cases hm : GRH.CharacterMoment.Covers d a (0.8749570698:ℝ) ((h:ℝ)+1)
  · exact GRH.character_moment_first_and_covered_grids d ψ hψ h (Or.inr hm)
  by_cases hlevels : h=0 ∧ (d ∣ 102 ∨ d ∣ 114)
  · exact GRH.weighted_energy_first_and_covered_grids d ψ hψ h (Or.inl hlevels)
  by_cases he : GRH.WeightedEnergy.Covers d a (0.8749570698:ℝ) ((h:ℝ)+1)
  · exact GRH.weighted_energy_first_and_covered_grids d ψ hψ h (Or.inr he)
  exact GRH.primitive_dirichlet_grids_outside_weighted_energy d ψ hprim hψ h hg hw hm he

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by
  by_cases hhi : (0.8749570698 : ℝ) < σ
  · exact (GRH.centered_moebius_square_block_control q a ha).2 σ hhi hone
  · have hRH := MasulloRH.riemannHypothesis_of_cofinal_negative_theta_gram
      MasulloRH.cofinal_theta_gram_negative_direction
    apply (GRH.centered_moebius_bound_iff_square_residue_bias_of_riemannHypothesis
      hRH q a ha σ hhalf hone).2
    by_cases hcard : q.totient = 1
    · exact Or.inl hcard
    · apply Or.inr
      have hrecord := le_of_not_gt hhi
      let α : ℝ := (1/2 + σ)/2
      have hα : (1/2:ℝ) ≤ α := by dsimp [α]; linarith
      have hσ : α < σ := by dsimp [α]; linarith
      obtain ⟨C, hC, h⟩ := GRH.moebius_residue_bias_of_primitive_zero_free_band q α σ hα
        (hσ.le.trans hrecord) hσ
        (fun d _ _ ψ hp hψ s hs hr =>
          (GRH.dirichlet_band_nonzero_iff_cofinal_finite_grids d ψ hψ (0.8749570698:ℝ)
            (by norm_num) (by norm_num)).2
            (certified_grid d ψ hp hψ) s (hα.trans_lt hs) hr) a ha
      refine ⟨C, hC, ?_⟩
      intro u
      have e : ((u^2 : ℕ) : ℝ) = (u:ℝ)^2 := by norm_cast
      rw [← e]
      exact h (u^2)
