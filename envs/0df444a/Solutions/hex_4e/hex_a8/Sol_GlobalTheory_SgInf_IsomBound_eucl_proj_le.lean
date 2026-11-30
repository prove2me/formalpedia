-- Prove2me | solution 1 for GlobalTheory.SgInf.IsomBound.eucl_proj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:37:14.188478+00:00
-- url     : https://prove2.me/submissions/51bffc9e-b6b4-4280-80bc-35b23521c14c

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames
import Theorems.hex_d7.hex_bd.Thm_GlobalTheory_SgInf_IsomBound_norm_star_dot_le
import Theorems.hex_b7.hex_d8.Thm_GlobalTheory_SgInf_IsomBound_eucl_mulVec_of_unitary
import Theorems.hex_59.hex_65.Thm_GlobalTheory_SgInf_IsomBound_famH_mulVec_apply
import Theorems.hex_da.hex_f5.Thm_GlobalTheory_SgInf_IsomBound_eucl_fam_mulVec_le
import Theorems.hex_fb.hex_84.Thm_GlobalTheory_SgInf_IsomBound_sum_norm_mulVec_le
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_SgInf_FrameBound_eucl_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
namespace GlobalTheory.SgInf.IsomBound
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ * H = 1) (b b' : ι → Fin n → ℂ)
    (Ti : Matrix ι ι ℂ) (M M' : ℝ) (hM' : 0 ≤ M') (hM : ∀ i, eucl (b i) ≤ M) (hb' : ∀ i, eucl (b' i) ≤ M')
    (u : Fin n → ℂ) :
    eucl (fam b' *ᵥ (Ti *ᵥ ((fam b)ᴴ *ᵥ (H *ᵥ u)))) ≤ M' * ((∑ i, ∑ j, ‖Ti i j‖) * (M * eucl u)) := by
  refine (eucl_fam_mulVec_le b' M' hb' _).trans (mul_le_mul_of_nonneg_left ?_ hM')
  refine sum_norm_mulVec_le Ti _ _ fun j => ?_
  rw [famH_mulVec_apply]
  refine (norm_star_dot_le _ _).trans ?_
  rw [eucl_mulVec_of_unitary hH]
  exact mul_le_mul_of_nonneg_right (hM j) (eucl_nonneg _)
end GlobalTheory.SgInf.IsomBound
