-- Prove2me | solution 1 for GlobalTheory.FockDegreeGap.errors_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:48:02.52494+00:00
-- url     : https://prove2.me/submissions/c2d8bb2d-4237-4044-baf6-405121c41648

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Theorems.hex_8e.hex_bb.Thm_GlobalTheory_FockDegreeGap_ranks_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cf.hex_b7.Thm_GlobalTheory_HCEntries_eta_k_le
import Theorems.hex_75.hex_71.Thm_GlobalTheory_HCEntries_one_le_n
import Theorems.hex_a9.hex_21.Thm_P2M_GlobalTheory_HCEntries_b__Sc_le_1a83bbe05a86
import Theorems.hex_39.hex_94.Thm_P2M_GlobalTheory_HCEntries_b__pos_37a30989fb9b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
open GlobalTheory GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.FockDegreeGap
theorem _root_.solution (h : SizesAt L) (P : ParameterChoice' D L) :
    (D.R.k : ℝ) * L.Sc ≤ L.sc.b ∧ (D.R.m : ℝ) * ((D.R.t : ℝ) + 1) * L.etaSz ≤ L.sc.b ∧
      (D.R.k : ℝ) * D.R.N D.R.m ≤ L.sc.b := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hE, -, hS, -⟩ := h
  have hb' := GlobalTheory.HCEntries.b'_pos L
  have hbb : L.sc.b' ≤ L.sc.b := by linarith [GlobalTheory.HCEntries.b'_Sc_le hS, L.Sc_pos]
  have a6 : L.sc.w'' D.R.n ≤ L.sc.b' :=
    div_le_self hb'.le (one_le_mul_of_one_le_of_one_le L.sc.one_lt_alt.le (GlobalTheory.HCEntries.one_le_n D))
  refine ⟨by linarith [P.kS_le], by linarith [P.mteta], ?_⟩
  have he := (GlobalTheory.HCEntries.eta_k_le hE).1
  have h1 := P.h0_ge.2.2.2.2.1
  have hm : (1 : ℝ) ≤ D.R.m := by exact_mod_cast (by have := D.R.two_le_m; omega : 1 ≤ D.R.m)
  have h2 : LevelStarExponents.h0 L ≤ L.etaSz := div_le_self L.etaSz_pos.le hm
  obtain ⟨r1, r2⟩ := ranks_le D
  have ht : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have hN : (1 : ℝ) ≤ D.R.N D.R.m := by linarith
  have h3 : (D.R.k : ℝ) * D.R.N D.R.m ≤ (D.R.N D.R.m : ℝ) ^ 2 := by nlinarith
  have h4 : (D.R.N D.R.m : ℝ) ^ 2 ≤ (D.R.N D.R.m : ℝ) ^ 3 := pow_le_pow_right₀ hN (by norm_num)
  have h5 : (0 : ℝ) ≤ (D.R.N D.R.m : ℝ) ^ 3 := by positivity
  linarith
end GlobalTheory.FockDegreeGap
