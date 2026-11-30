-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coeff_two_det_hermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:33:47.948727+00:00
-- url     : https://prove2.me/submissions/167509eb-1d0e-4354-b036-769747dcd8f0

import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ea.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_LeadingMinorConjDiagonal
import Theorems.hex_26.hex_4d.Thm_ReciprocityTheory_ChartRestriction_DS_coeff_prod_one_add_low
import Theorems.hex_ac.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_conj_polynomial_diagonal
import Theorems.hex_30.hex_52.Thm_ReciprocityTheory_ChartRestriction_DS_trace_conj_eq_trace_of_conjTranspose_mul_self
import Theorems.hex_92.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_sq_conj_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open Polynomial
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian) :
    2 * (det (1 + (X : ℂ[X]) • A.map C)).coeff 2 = (trace A) ^ 2 - trace (A * A) := by
  set U : Matrix (Fin m) (Fin m) ℂ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ) with hU
  set ν : Fin m → ℂ := fun s => ((hA.eigenvalues s : ℝ) : ℂ) with hν
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.prop
  have hUU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.prop
  have hAeq : A = U * diagonal ν * Uᴴ := hA.spectral_theorem
  have hconj := conj_polynomial_diagonal U hUU ν
  have hdU : (U.map C).det * ((Uᴴ).map C).det = 1 := by
    rw [← Matrix.det_mul, ← Matrix.map_mul, hUU, Matrix.map_one _ (map_zero C) (map_one C), Matrix.det_one]
  have hdet : (1 + (X : ℂ[X]) • (U * diagonal ν * Uᴴ).map C).det = ∏ s, (1 + X * C (ν s)) := by
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm ((U.map C).det), mul_assoc,
      hdU, mul_one]
  rw [hAeq, hdet, (coeff_prod_one_add_low Finset.univ ν).2.2, sq_conj_diagonal U ν hUU', trace_conj_eq_trace_of_conjTranspose_mul_self U _ hUU',
    trace_conj_eq_trace_of_conjTranspose_mul_self U _ hUU', Matrix.trace_diagonal, Matrix.trace_diagonal]
end ReciprocityTheory.ChartRestriction.DS
