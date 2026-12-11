-- Prove2me | solution 1 for GlobalTheory.CovTop.WtShape.cZeroN_le_TO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:24:26.281995+00:00
-- url     : https://prove2.me/submissions/4244abf1-e559-4edb-8f90-66b326ec08ee

import Mathlib
import Definitions.hex_4f.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuoIff
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_46.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifOfSpaceEq
import Definitions.hex_41.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterPrecisionLeLengthAndRank
import Definitions.hex_78.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EntRCloudSub
import Theorems.hex_ee.hex_b3.Thm_GlobalTheory_CovTop_WtShape_six_le_r
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_cd.hex_9c.Thm_Formalism_FrobeniusOrbits_Cond_two_dvd
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ee.hex_aa.Thm_GlobalTheory_CovTop_cZeroN_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.WtShape
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P)
namespace GlobalTheory.CovTop.WtShape
theorem _root_.solution (j : ℕ) : cZeroN D j ≤ 12 * T.TO := by
  have h1 := cZeroN_le D j
  have h2 := T.TO_11D2
  have h6 := six_le_r D.R
  have h3 : D.R.r ^ 4 ≤ 6 * (D.R.r.choose 2) ^ 2 := by
    obtain ⟨s, hs⟩ : ∃ s, D.R.r = s + 1 := ⟨D.R.r - 1, by omega⟩
    have e : 2 * (D.R.r.choose 2) = D.R.r * s := by
      rw [hs, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_cancel' (by
        rw [mul_comm]; exact (Nat.even_mul_succ_self s).two_dvd)]
    have e2 : 4 * (D.R.r.choose 2) ^ 2 = D.R.r ^ 2 * s ^ 2 := by
      rw [← mul_pow, ← e]; ring
    have e3 : 4 * D.R.r ^ 2 ≤ 6 * s ^ 2 := by
      have : 5 ≤ s := by omega
      rw [hs]; nlinarith
    have e4 : D.R.r ^ 2 * (4 * D.R.r ^ 2) ≤ D.R.r ^ 2 * (6 * s ^ 2) := Nat.mul_le_mul_left _ e3
    nlinarith
  have h4 : D.R.f ^ 2 * D.R.r ^ 4 ≤ D.R.f ^ 2 * (6 * (D.R.r.choose 2) ^ 2) := Nat.mul_le_mul_left _ h3
  rw [T.Dp_eq, mul_pow] at h2
  nlinarith
end GlobalTheory.CovTop.WtShape
