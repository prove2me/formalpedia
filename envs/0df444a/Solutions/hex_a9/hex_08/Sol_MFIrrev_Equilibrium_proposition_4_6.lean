-- Prove2me | solution 1 for MFIrrev.Equilibrium.proposition_4_6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:40:41.982732+00:00
-- url     : https://prove2.me/submissions/9d7bb8c3-1fad-47f4-931d-38821fd1c379
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_32.hex_47.Thm_MFIrrev_Equilibrium_stationary_cdf_characterization
import Theorems.hex_9b.hex_f9.Thm_MFIrrev_Equilibrium_PiCDF_solves_4_26
import Theorems.hex_d3.hex_b6.Thm_MFIrrev_Equilibrium_PiCDF_monotone_nonneg

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

open MFIrrev.Equilibrium in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (a : Fin 2 → ℝ) (ha0 : 0 < a 0) (ha01 : a 0 < a 1)
    (θ1 θ2 : ℝ) (hθ12 : θ1 < θ2) (hθ2 : θ2 < 0) (hroot1 : phiBar m θ1 = 0) (hroot2 : phiBar m θ2 = 0)
    (A1 A2 B1 B2 : ℝ)
    (hsys : Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2)
    (hsys_unique : ∀ A1' A2' B1' B2' : ℝ,
      Sys431 m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1' A2' B1' B2' →
        A1' = A1 ∧ A2' = A2 ∧ B1' = B1 ∧ B2' = B2)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧
      (∀ y : ℝ, 0 < y → ∀ j : Fin 2,
        μ (Iic y ×ˢ {j}) = ENNReal.ofReal
          (PiCDF m (Real.log (a 0)) (Real.log (a 1)) θ1 θ2 A1 A2 B1 B2 (Real.log y) j)) ∧
      (∀ j : Fin 2, μ (Iic 0 ×ˢ {j}) = 0) := by
  have ha1 : 0 < a 1 := ha0.trans ha01
  have hb : Real.log (a 0) < Real.log (a 1) := Real.log_lt_log ha0 ha01
  obtain ⟨μ, hμ, h0, hF⟩ := stationary_cdf_characterization m hδ hσ hp P S hS a
    (fun j => by fin_cases j <;> assumption) x hx i
  obtain ⟨z0, z1, hcont, hc1, hc2a, hc2b, hode, hlim⟩ :=
    PiCDF_solves_4_26 m hδ hσ hp _ _ θ1 θ2 A1 A2 B1 B2 hb hθ12 hθ2 hroot1 hroot2 hsys
  refine ⟨μ, hμ, fun y hy j => hF _ ?_ ?_ hcont ?_ ?_ ?_ hlim y hy j, h0⟩
  · intro j
    exact (PiCDF_monotone_nonneg m hδ hσ hp _ _ θ1 θ2 A1 A2 B1 B2 hb hθ12 hθ2 hroot1 hroot2 hsys j).1
  · intro j z hz
    fin_cases j
    · exact z0 z hz
    · exact z1 z hz
  · intro j
    fin_cases j
    · exact hc1
    · exact hc2b.of_le (by norm_num)
  · intro j
    fin_cases j
    · exact hc2a
    · exact hc2b.mono (fun z hz => by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
        exact hz.2)
  · intro j z hz hz0 hz1
    exact hode j z (by fin_cases j <;> simpa using hz) hz1
