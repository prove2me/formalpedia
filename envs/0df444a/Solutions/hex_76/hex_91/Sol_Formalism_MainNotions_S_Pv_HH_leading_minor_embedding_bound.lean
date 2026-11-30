-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.leading_minor_embedding_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:18:40.911333+00:00
-- url     : https://prove2.me/submissions/96310449-3fdf-4e2b-9652-9baa03895e9b

import Definitions.hex_a3.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadMinorEZhatOMNorm
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_fc.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_LeadingMinorEmbeddingBound
import Theorems.hex_26.hex_c3.Thm_P2M_Formalism_MainNotions_S_Pv_HH_rdE_pos__278e7699e2a5
import Theorems.hex_04.hex_d8.Thm_Formalism_MainNotions_S_Pv_HH_one_le_R1
import Theorems.hex_05.hex_8d.Thm_Formalism_MainNotions_S_Pv_HH_norm_le_absDl
import Theorems.hex_83.hex_c7.Thm_Formalism_MainNotions_S_Pv_HH_max_one_le_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_b9.hex_18.Thm_Formalism_MainNotions_S_Pv_HH_max_mul_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open Finset NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.BesselShellMomentBounds
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution (Z : GramM D) (b C : ℝ) (hb : 1 ≤ b) (hC : 0 ≤ C) (τ : D.what₂.Tau) (l : ℕ)
    (hl : l ∈ Finset.Icc 1 (D.R.rS + 1)) : max 1 ‖embS D τ (leadMinorE Z l)‖ ≤
      (R1 D * b ^ (C * (D.R.m : ℝ) ^ 2)) * max 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2)) := by
  have hH : 1 ≤ b ^ (C * (D.R.m : ℝ) ^ 2) := Real.one_le_rpow hb (by positivity)
  have hR := one_le_R1 D
  have hl' : l ≤ D.R.rS + 1 := (Finset.mem_Icc.1 hl).2
  have h0 : 0 ≤ absDl D Z l τ := by
    unfold absDl absReal; exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (rdE_pos' D).le _)
  calc max 1 ‖embS D τ (leadMinorE Z l)‖ ≤ max 1 (absDl D Z l τ * R1 D) := max_le_max le_rfl (norm_le_absDl D Z l hl' τ)
    _ ≤ R1 D * max 1 (absDl D Z l τ) := by
        rw [mul_comm]
        refine le_trans (max_mul_le (by linarith) h0) ?_
        rw [max_eq_right hR]
    _ ≤ R1 D * (b ^ (C * (D.R.m : ℝ) ^ 2) * max 1 (absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (max_one_le_mul hH h0) (by linarith)
    _ = _ := by ring
end Formalism.MainNotions.S.Pv.HH
