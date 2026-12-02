-- Prove2me | solution 1 for DeGiorgi.deGiorgi_preiter_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:31:27.292505+00:00
-- url     : https://prove2.me/submissions/63aefb0e-0137-4356-be05-4d2937a8338a

import Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
import Definitions.hex_99.hex_de.Def_DeGiorgi_DeGiorgiIteration_Recurrence
import Theorems.hex_d5.hex_af.Thm_DeGiorgi_deGiorgi_recurrence_closeout
import Theorems.hex_4d.hex_89.Thm_DeGiorgi_deGiorgi_preiter_to_recurrence
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
namespace DeGiorgi
theorem _root_.solution
    {Aseq : ℕ → ℝ} {d : ℕ}
    (hd : 2 < (d : ℝ))
    {K lamStar : ℝ} (hK : 0 < K) (hLamStar : 0 < lamStar)
    (hA_nonneg : ∀ n, 0 ≤ Aseq n)
    (hpre :
      ∀ n,
        Aseq (n + 1) ≤
          K / ((deGiorgiRadius n - deGiorgiRadius (n + 1)) ^ 2 *
            (deGiorgiLevel lamStar (n + 1) - deGiorgiLevel lamStar n) ^ (4 / (d : ℝ))) *
          Aseq n ^ (1 + 2 / (d : ℝ)))
    (hsmall :
      Aseq 0 ≤
        (deGiorgiRecurrenceCoeff d K lamStar) ^ (-(1 : ℝ) / (2 / (d : ℝ))) *
          (deGiorgiRecurrenceBase d) ^ (-(1 : ℝ) / (2 / (d : ℝ)) ^ 2)) :
    Tendsto Aseq atTop (nhds 0) := by
  have hα : 0 < 2 / (d : ℝ) := by positivity
  have hB : 1 < deGiorgiRecurrenceBase d := by
    dsimp [deGiorgiRecurrenceBase]
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).2 (Or.inl ⟨by norm_num, by positivity⟩)
  have hC : 0 < deGiorgiRecurrenceCoeff d K lamStar := by
    dsimp [deGiorgiRecurrenceCoeff]
    positivity
  have hrec :
      ∀ n,
        Aseq (n + 1) ≤
          deGiorgiRecurrenceCoeff d K lamStar *
            deGiorgiRecurrenceBase d ^ n *
            Aseq n ^ (1 + 2 / (d : ℝ)) :=
    deGiorgi_preiter_to_recurrence hLamStar hpre
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    deGiorgi_recurrence_closeout hC hB hα hA_nonneg hrec hsmall ε hε
  exact ⟨N, fun n hn => by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hA_nonneg n)]
    exact hN n hn⟩
end DeGiorgi
