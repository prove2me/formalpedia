-- Prove2me | solution 1 for GlobalTheory.Count.Cartan.dOp_polar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:41.500147+00:00
-- url     : https://prove2.me/submissions/7693e69d-13e0-4cb0-afcf-9bbd4815b65f

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_f2.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormPosOfIsUnit
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_Count_Cartan_dOp_eq
import Theorems.hex_ff.hex_c8.Thm_GlobalTheory_Count_Cartan_exists_diag
import Theorems.hex_79.hex_68.Thm_GlobalTheory_Count_Cartan_exp_diag
import Theorems.hex_fa.hex_c4.Thm_GlobalTheory_Count_Cartan_norm_unitary_mul
import Theorems.hex_a0.hex_35.Thm_GlobalTheory_Count_Cartan_norm_mul_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.REAL Matrix NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Cartan
variable {n : ℕ}
namespace GlobalTheory.Count.Cartan
theorem _root_.solution (hn : 1 ≤ n) {k X : Matrix (Fin n) (Fin n) ℂ} (hk : k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hX : X.IsHermitian) : ∃ j, dOp (k * NormedSpace.exp X) = hX.eigenvalues j ∧
      ∀ i, hX.eigenvalues i ≤ hX.eigenvalues j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ hX.eigenvalues Finset.univ_nonempty
  refine ⟨j, ?_, fun i => hj i (Finset.mem_univ i)⟩
  obtain ⟨U, hU, hU', hXU⟩ := exists_diag hX
  have hUu : U ∈ Matrix.unitaryGroup (Fin n) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
  have hUhu : Uᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hU'
  rw [dOp_eq, norm_unitary_mul hk]
  conv_lhs => rw [hXU]
  rw [exp_diag hU hU', norm_mul_unitary hUhu, norm_unitary_mul hUu, Matrix.l2_opNorm_diagonal]
  have hnorm : ∀ i, ‖((Real.exp (hX.eigenvalues i) : ℝ) : ℂ)‖ = Real.exp (hX.eigenvalues i) := by
    intro i
    rw [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  have hsup : ‖(fun i => ((Real.exp (hX.eigenvalues i) : ℝ) : ℂ))‖ = Real.exp (hX.eigenvalues j) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => ?_
      rw [hnorm]
      exact Real.exp_le_exp.mpr (hj i (Finset.mem_univ i))
    · have := norm_le_pi_norm (fun i => ((Real.exp (hX.eigenvalues i) : ℝ) : ℂ)) j
      rwa [hnorm] at this
  rw [hsup, Real.log_exp]
end GlobalTheory.Count.Cartan
