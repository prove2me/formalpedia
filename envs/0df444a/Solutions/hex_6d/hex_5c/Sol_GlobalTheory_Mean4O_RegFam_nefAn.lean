-- Prove2me | solution 1 for GlobalTheory.Mean4O.RegFam.nefAn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:13:12.800361+00:00
-- url     : https://prove2.me/submissions/1051a869-db73-43c9-bdc9-39c2b07b6267

import Mathlib
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_41.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulLogInvSqDivLeSmall
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpAndLogPowerLeLinear
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtSubConst
import Theorems.hex_2a.hex_27.Thm_GlobalTheory_Mean4O_RegFam_levi_nonneg
import Theorems.hex_55.hex_cd.Thm_GlobalTheory_Mean4O_RegFam_psh_of_levi
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_62.hex_15.Thm_GlobalTheory_Mean4O_Deg_leviAt_const
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_40.hex_b0.Thm_GlobalTheory_Mean4O_Deg_smooth_const
import Theorems.hex_5f.hex_ff.Thm_GlobalTheory_mul_log_inv_sq_div_le_small
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_f3.hex_9d.Thm_ReciprocityTheory_AnForm_P_TailBoundAlt_isPsh_of_isPosPot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.RegFam
open GlobalTheory.Mean4O.Deg (leviAt_add leviAt_rsmul leviAt_const smooth_const)
variable {e : ℕ} {M : Man e} {ι : Type} [Fintype ι] {N : ℕ} {F : An M ι N}
namespace GlobalTheory.Mean4O.RegFam
theorem _root_.solution (hth : ∀ u σ, IsPotential (M.A σ) (F.th u σ)) (h : F.InS) : F.NefAn := by
  obtain ⟨s₀, hs₀, C, h⟩ := h
  intro u hu ε hε σ
  obtain ⟨s₁, hs₁, hs₁', h₁⟩ := GlobalTheory.mul_log_inv_sq_div_le_small C ‖u‖ ε hε
  have hs : 0 < min s₀ s₁ := lt_min hs₀ hs₁
  obtain ⟨hg, hp, -⟩ := h u hu _ hs (min_le_left _ _) _ rfl σ
  have h2 := h₁ _ hs (min_le_right _ _)
  have h3 : min s₀ s₁ * min (ε / 2) (1 / 4) ≤ ε := by
    have a : min (ε / 2) (1 / 4) ≤ ε / 2 := min_le_left _ _
    have b : min s₀ s₁ ≤ s₁ := min_le_right _ _
    have c : 0 < min (ε / 2) (1 / 4) := lt_min (by linarith) (by norm_num)
    nlinarith
  obtain ⟨-, -, hO, hOp, -⟩ := M.bd σ
  have pF := isPotential_ofFun _ _ hg
  have pO := fun t => isPotentialRsmul _ t _ hO
  refine ⟨_, hg, psh_of_levi (isPotentialAdd _ _ _ (isPotentialAdd _ _ _ (hth u σ) (pO _)) pF) fun j y hy w => ?_⟩
  have a := levi_nonneg hp j hy w
  have h0 := levi_nonneg (ReciprocityTheory.AnForm.P.TailBoundAlt.isPsh_of_isPosPot _ _ hOp) j hy w
  rw [leviAt_add _ (isPotentialAdd _ _ _ (hth u σ) pF) (pO _) j hy, leviAt_add _ (hth u σ) pF j hy, leviAt_rsmul] at a
  rw [leviAt_add _ (isPotentialAdd _ _ _ (hth u σ) (pO _)) pF j hy, leviAt_add _ (hth u σ) (pO _) j hy, leviAt_rsmul]
  have := mul_le_mul_of_nonneg_right (h2.trans h3) h0
  linarith
end GlobalTheory.Mean4O.RegFam
