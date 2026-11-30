-- Prove2me | solution 1 for GlobalTheory.T.degree_line_lattice_eq_log_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:21:36.714135+00:00
-- url     : https://prove2.me/submissions/da1a266c-435b-4814-91f9-32309bab86e8

import Mathlib
import Definitions.hex_2b.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLineLatticeEqLogIndex
import Mathlib
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_7f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLineLatticeEqLogIndexStatement
import Theorems.hex_6e.hex_8a.Thm_GlobalTheory_finrank_mul_deg_lineLat_add_sum_log_nrm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (h : HermFam K (Fin m → K)) (L : Submodule (𝓞 K) (Fin m → K)) (x : Fin m → K) (a : K), L.FG → x ≠ 0 → a ≠ 0 → a • x ∈ L → (Module.finrank ℚ K : ℝ) * deg h (lineLat L x) + ∑ σ : K →+* ℂ, Real.log (h.nrm σ x) = Real.log ((Submodule.span (𝓞 K) {a}).toAddSubgroup.relIndex (L.comap ((LinearMap.toSpanSingleton K (Fin m → K) x).restrictScalars (𝓞 K))).toAddSubgroup : ℝ) - ∑ σ : K →+* ℂ, Real.log ‖σ a‖ := by
  first | exact @GlobalTheory.finrank_mul_deg_lineLat_add_sum_log_nrm | exact GlobalTheory.finrank_mul_deg_lineLat_add_sum_log_nrm | (intros; apply GlobalTheory.finrank_mul_deg_lineLat_add_sum_log_nrm <;> assumption)
end _root_.GlobalTheory.T
