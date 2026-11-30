-- Prove2me | solution 15 for GRH.centered_moebius_progression_bilinear_power_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T00:18:46.867976+00:00
-- url     : https://prove2.me/submissions/652e6a54-eb87-470d-ab5d-b4e65732e6e9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_9d.hex_93.Thm_MasulloRH_riemann_hypothesis_of_unbounded_factorial_gram_tests
import Theorems.hex_bc.hex_76.Thm_MasulloRH_factorial_grid_four_passes_first_32_billion_gaussian_tests
import Theorems.hex_1f.hex_bf.Thm_MasulloRH_factorial_gram_negative_direction_from_32_billion
import Theorems.hex_35.hex_45.Thm_GRH_riemannHypothesis_iff_modulus_one_centered_moebius_bound
import Theorems.hex_ca.hex_a2.Thm_GRH_centered_moebius_square_block_control
import Theorems.hex_58.hex_38.Thm_GRH_centered_moebius_bound_iff_square_residue_bias_of_riemannHypothesis
import Theorems.hex_fb.hex_1f.Thm_GRH_moebius_residue_bias_of_primitive_zero_free_band
import Theorems.hex_6e.hex_67.Thm_GRH_dirichlet_band_nonzero_iff_cofinal_finite_grids
import Theorems.hex_26.hex_40.Thm_GRH_primitive_dirichlet_grid_of_dyadic_representatives
import Theorems.hex_6e.hex_e4.Thm_GRH_dirichlet_grid_inverse_and_reflected_cells
import Theorems.hex_55.hex_e2.Thm_GRH_quartic_twenty_nine_conjugate_first_grids
import Theorems.hex_43.hex_20.Thm_GRH_dirichlet_grid_of_period_cover
import Theorems.hex_45.hex_58.Thm_GRH_dirichlet_grid_of_weighted_prefix_cover
import Theorems.hex_1a.hex_7f.Thm_GRH_dirichlet_nonzero_of_character_moment_cover
import Theorems.hex_3f.hex_77.Thm_GRH_dirichlet_nonzero_of_weighted_character_energy
import Theorems.hex_f0.hex_5f.Thm_GRH_dirichlet_rectangle_nonzero_iff_finite_grid
import Theorems.hex_c3.hex_17.Thm_GRH_primitive_dirichlet_dyadic_representative_certificates
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open GRH.DyadicCharacterGrid GRH.DirichletGrid

private theorem certified_grid (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d)
    (hprim : χ.IsPrimitive) (hne : χ≠1) (h : ℕ) :
    ∃ m : ℕ, Passes χ (left (0.8749570698:ℝ) h) (0.8749570698:ℝ) ((h:ℝ)+1) m := by
  apply GRH.primitive_dirichlet_grid_of_dyadic_representatives χ hprim hne (0.8749570698:ℝ)
    (by norm_num) (by norm_num) ?_ h
  intro ψ hp hn ho k
  let b : ℝ := 0.8749570698
  let a := left b (index k)
  let H := (index k:ℝ)+1
  have hm : 1 ≤ H := by dsimp [H];linarith [Nat.cast_nonneg (α:=ℝ) (index k)]
  have hh : 0 ≤ H := by linarith
  have hpos : (0:ℝ) ≤ b-1/2 := by norm_num [b]
  have ha : (1/2:ℝ) ≤ a := le_add_of_nonneg_right (div_nonneg hpos hh)
  have hab : a ≤ b := by
    have v := div_le_self hpos hm
    change 1/2+(b-1/2)/H ≤ b
    linarith
  have pack (g : ∃ m : ℕ, Passes ψ a b H m) : ∃ m : ℕ, Checks ψ a b H m := by
    obtain ⟨m,hm⟩ := g
    exact ⟨m,(GRH.dirichlet_grid_inverse_and_reflected_cells ψ a b H m).2.2 hm⟩
  by_cases h29 : index k=0 ∧ d=29 ∧ (ψ 2=Complex.I ∨ ψ 2= -Complex.I)
  · rcases h29 with ⟨e,rfl,hv⟩
    apply pack (GRH.quartic_twenty_nine_conjugate_first_grids ψ hv a b H hab (by norm_num [b]) hh ?_)
    exact Or.inl ⟨by norm_num [a,left,b,e],by norm_num [H,e]⟩
  by_cases hg : GRH.DirichletPeriod.Covers d a H
  · exact pack (GRH.dirichlet_grid_of_period_cover d ψ hn a b H ha hab (by norm_num [b]) hh hg)
  by_cases hw : GRH.DirichletPrefix.Covers d a b H
  · exact pack (GRH.dirichlet_grid_of_weighted_prefix_cover d ψ hn a b H ha hab (by norm_num [b]) hh hw)
  by_cases hmom : GRH.CharacterMoment.Covers d a b H
  · apply pack ((GRH.dirichlet_rectangle_nonzero_iff_finite_grid d ψ hn a b H ha hab (by norm_num [b]) hh).1 ?_)
    exact fun z hz => GRH.dirichlet_nonzero_of_character_moment_cover d ψ hn a b H hmom z hz.1.1 hz.1.2 (abs_le.mpr hz.2)
  by_cases he : GRH.WeightedEnergy.Covers d a b H
  · apply pack ((GRH.dirichlet_rectangle_nonzero_iff_finite_grid d ψ hn a b H ha hab (by norm_num [b]) hh).1 ?_)
    exact fun z hz => GRH.dirichlet_nonzero_of_weighted_character_energy d ψ hn a b H he z hz.1.1 hz.1.2 (abs_le.mpr hz.2)
  exact GRH.primitive_dirichlet_dyadic_representative_certificates d ψ hp hn ho k hg hw hmom he h29

theorem solution
    (q : ℕ) [NeZero q] (a : ZMod q) (ha : IsUnit a) (σ : ℝ)
    (hhalf : (1 / 2 : ℝ) < σ) (hone : σ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |GRH.centeredMoebiusBilinear q a N| ≤ C * ((N : ℝ) + 1) ^ σ := by
  by_cases hhi : (0.8749570698 : ℝ) < σ
  · exact (GRH.centered_moebius_square_block_control q a ha).2 σ hhi hone
  · have hRH := MasulloRH.riemann_hypothesis_of_unbounded_factorial_gram_tests
      (fun j _ => by
      by_cases h : j < 32000000000
      · exact ⟨4,MasulloRH.factorial_grid_four_passes_first_32_billion_gaussian_tests j h⟩
      · exact MasulloRH.factorial_gram_negative_direction_from_32_billion j (by omega))
    by_cases hq : q=1
    · subst q
      have ea : a=1 := Subsingleton.elim _ _
      rw [ea]
      exact GRH.riemannHypothesis_iff_modulus_one_centered_moebius_bound.mp hRH σ hhalf hone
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
