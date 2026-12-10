-- Prove2me | solution 1 for GlobalTheory.T.skew_eq_sum_rank_one_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T10:48:12.293539+00:00
-- url     : https://prove2.me/submissions/58a7db15-b93c-4ce0-823e-ddba843d8308

import Mathlib
import Definitions.hex_26.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SkewEqSumRankOneIsotropic
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_8b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SkewEqSumRankOneIsotropicStatement
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_2c.hex_5c.Thm_GlobalTheory_UnipKill_skew_eq_sum_rk1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (G : Matrix (Fin N) (Fin N) E) (κ : E), (∀ a b, cc (G a b) = G b a) → G.det ≠ 0 → cc κ = -κ → κ ≠ 0 → ∀ (W : Submodule E (Fin N → E)), (∀ u ∈ W, ∀ v ∈ W, herm G u v = 0) → ∀ n : Matrix (Fin N) (Fin N) E, IsSkew G n → (∀ y, n.mulVec y ∈ W) → ∃ (d : ℕ) (ξ : Fin d → Fin N → E) (t : Fin d → E), (∀ j, ξ j ∈ W) ∧ (∀ j, cc (t j) = t j) ∧ n = ∑ j, (t j * κ) • rk1 G (ξ j) (ξ j) := by
  first | exact @GlobalTheory.UnipKill.skew_eq_sum_rk1 | exact GlobalTheory.UnipKill.skew_eq_sum_rk1 | (intros; apply GlobalTheory.UnipKill.skew_eq_sum_rk1 <;> assumption)
end _root_.GlobalTheory.T
