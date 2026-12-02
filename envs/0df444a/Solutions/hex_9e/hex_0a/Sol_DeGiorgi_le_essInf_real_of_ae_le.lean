-- Prove2me | solution 1 for DeGiorgi.le_essInf_real_of_ae_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:45:01.443691+00:00
-- url     : https://prove2.me/submissions/4d7cb2b2-d401-4dc2-bdf5-b6aff42deeca

import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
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
open MeasureTheory Filter Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {μ : Measure E} (hμ : μ ≠ 0) {u : E → ℝ} {c : ℝ}
    (hlow : ∀ᵐ x ∂μ, c ≤ u x) :
    c ≤ essInf u μ := by
  rw [essInf_eq_sSup]
  refine le_csSup ?_ ?_
  · obtain ⟨N, hN_nonzero⟩ : ∃ N : ℕ, μ {x | u x ≤ N} ≠ 0 := by
      by_contra hN
      have hnull : ∀ N : ℕ, μ {x | u x ≤ N} = 0 := by
        intro N
        exact Classical.byContradiction fun hNZ => hN ⟨N, hNZ⟩
      have huniv : (⋃ N : ℕ, {x | u x ≤ N}) = Set.univ := by
        ext x
        constructor
        · intro _
          simp
        · intro _
          obtain ⟨N, hNx⟩ := exists_nat_ge (u x)
          exact Set.mem_iUnion.2 ⟨N, hNx⟩
      have hzero : μ Set.univ = 0 := by
        calc
          μ Set.univ = μ (⋃ N : ℕ, {x | u x ≤ N}) := by rw [huniv]
          _ = 0 := measure_iUnion_null hnull
      exact hμ (Measure.measure_univ_eq_zero.mp hzero)
    refine ⟨(N : ℝ), ?_⟩
    intro a ha
    rw [Set.mem_setOf_eq] at ha
    by_contra hle
    push_neg at hle
    have hsubset : {x | u x ≤ (N : ℝ)} ⊆ {x | u x < a} := by
      intro x hx
      exact lt_of_le_of_lt hx hle
    exact hN_nonzero (measure_mono_null hsubset ha)
  · rw [Set.mem_setOf_eq]
    rw [ae_iff] at hlow
    simpa [not_le] using hlow
end DeGiorgi
