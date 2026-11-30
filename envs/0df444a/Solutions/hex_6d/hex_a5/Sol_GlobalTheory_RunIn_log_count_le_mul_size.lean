-- Prove2me | solution 1 for GlobalTheory.RunIn.log_count_le_mul_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:05:52.591344+00:00
-- url     : https://prove2.me/submissions/0beb49dd-1424-419d-a910-5e4f23bd4275

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_ea.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogLeOfLePowMulPow
import Theorems.hex_e0.hex_87.Thm_GlobalTheory_RunIn_log_le_of_le_pow_mul_pow
import Theorems.hex_ed.hex_a0.Thm_GlobalTheory_RunIn_frn_le_size_sub_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn
namespace GlobalTheory.RunIn
theorem _root_.solution : ∀ (D : D7) (B : WeightFamilies.Prov D) (large₂ : SizeData₂ D) (j : ℕ) (w : WeightFamilies.Wt D j) (N : ℕ) (Prw : ℝ), 2 ≤ large₂.sc.L → 0 < w.n → ReciprocityTheory.ChartRestriction.G.PullbackSections.SupBoundPageRows D large₂ w → OPO large₂ B → 38 * large₂.sc.L + PO D large₂ ≤ Prw → N ≤ (D.host.g 0 * D.host.g 1) ^ (D.R.f * D.R.r * w.n) * (Module.finrank ℚ B.KO * (1 + WeightAlgebra.DF w) ^ (D.R.f * D.R.r * w.n)) → Real.log N ≤ Prw * (w.size - 1) := by
  intro D B large₂ j w N Prw hL hn hp hO hPrw hN
  have hP : 0 ≤ PO D large₂ := by
    unfold PO
    have : 0 ≤ large₂.sc.L := by linarith
    positivity
  have hX : Real.log ((1 + WeightAlgebra.DF w : ℕ) : ℝ) ≤ 2 * large₂.sc.L := by
    rw [Nat.cast_add, Nat.cast_one]; exact hp.2.2.2.2.2.2.2.1
  have h := log_le_of_le_pow_mul_pow (by linarith) (by linarith) hP (hp.1 0) (hp.1 1) hO.1 hX hN
  have hs := frn_le_size_sub_one w
  have hf : 0 < D.R.f := by
    unfold Ranks.f Ranks.n; positivity
  have hr : 0 < D.R.r := by
    have := D.R.m_add_three_le_k
    unfold Ranks.r; omega
  have hm : (1 : ℝ) ≤ ((D.R.f * D.R.r * w.n : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos hf hr) hn
  generalize ((D.R.f * D.R.r * w.n : ℕ) : ℝ) = m at h hs hm
  generalize w.size - 1 = s at hs ⊢
  have hs0 : 0 ≤ s := by linarith
  calc Real.log N ≤ m * (2 * (9 * large₂.sc.L + 1) + 2 * large₂.sc.L) + PO D large₂ := h
    _ ≤ s * (38 * large₂.sc.L) + PO D large₂ * s := by
      have a1 : m * (2 * (9 * large₂.sc.L + 1) + 2 * large₂.sc.L) ≤ s * (38 * large₂.sc.L) :=
        mul_le_mul hs (by linarith) (by linarith) hs0
      have a2 : PO D large₂ ≤ PO D large₂ * s := le_mul_of_one_le_right hP (hm.trans hs)
      linarith
    _ = (38 * large₂.sc.L + PO D large₂) * s := by ring
    _ ≤ Prw * s := mul_le_mul_of_nonneg_right hPrw hs0
end GlobalTheory.RunIn
