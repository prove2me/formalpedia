-- Prove2me | solution 1 for GlobalTheory.T.exists_siegel_decomposition_mul_int_matrix_of_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:10:33.695358+00:00
-- url     : https://prove2.me/submissions/e4a2e023-ba67-4bab-b5dd-bf83266756f9

import Mathlib
import Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SiegelCover
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_5b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SiegelCoverStatement
import Theorems.hex_fb.hex_49.Thm_GlobalTheory_ClassFin_siegel_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι], ∃ C : ℝ, ∀ g : Matrix ι ι ℝ, g.det = 1 → ∃ γ : Matrix ι ι ℤ, γ.det = 1 ∧ ∃ k a n, IsSiegel C k a n ∧ g * γ.map (Int.cast : ℤ → ℝ) = k * diagonal a * n := by
  first | exact @GlobalTheory.ClassFin.siegel_cover | exact GlobalTheory.ClassFin.siegel_cover | (intros; apply GlobalTheory.ClassFin.siegel_cover <;> assumption)
end _root_.GlobalTheory.T
