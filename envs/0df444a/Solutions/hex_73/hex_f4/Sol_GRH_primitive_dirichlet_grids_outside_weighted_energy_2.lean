-- Prove2me | solution 2 for GRH.primitive_dirichlet_grids_outside_weighted_energy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:27:59.654476+00:00
-- url     : https://prove2.me/submissions/f666bb38-3bce-42c5-84a9-bcd73dd1d67c

import Definitions.hex_80.hex_fa.Def_GRH_DirichletGrid
import Definitions.hex_74.hex_d4.Def_GRH_DirichletPeriod
import Definitions.hex_45.hex_56.Def_GRH_WeightedEnergy
import Theorems.hex_a7.hex_f7.Thm_GRH_primitive_nonprincipal_below_record_grid_certificates
theorem _root_.solution
    (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (h : ℕ) (hgap : ¬ GRH.DirichletPeriod.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) ((h:ℝ)+1))
    (hweight : ¬ GRH.DirichletPrefix.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1))
    (hmoment : ¬ GRH.CharacterMoment.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1))
    (henergy : ¬ GRH.WeightedEnergy.Covers d
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1)) :
    ∃ m : ℕ, GRH.DirichletGrid.Passes ψ
      (1/2 + ((0.8749570698:ℝ)-1/2)/((h:ℝ)+1)) (0.8749570698:ℝ) ((h:ℝ)+1) m := by
  first
  | exact (GRH.primitive_nonprincipal_below_record_grid_certificates _ ψ hprim hψ h)
  | (intros; exact (GRH.primitive_nonprincipal_below_record_grid_certificates _ ψ hprim hψ h))
  | (apply GRH.primitive_nonprincipal_below_record_grid_certificates <;> first | assumption | infer_instance)
