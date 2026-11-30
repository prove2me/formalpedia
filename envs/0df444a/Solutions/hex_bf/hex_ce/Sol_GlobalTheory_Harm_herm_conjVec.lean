-- Prove2me | solution 1 for GlobalTheory.Harm.herm_conjVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:32:10.473004+00:00
-- url     : https://prove2.me/submissions/4ff5f8ff-5e2e-4450-8e21-21413da466aa

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SpanGridPerpVecEqOrbitSpanOfLe
import Definitions.hex_20.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L1NormRowBlockLeadingMinorProductLe
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_d4.hex_ef.Thm_GlobalTheory_DualFamily_herm_one_eq
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_ad.hex_b4.Thm_GlobalTheory_TraceDualMin_cc_cc
import Theorems.hex_0d.hex_1d.Thm_GlobalTheory_TraceDualMin_herm_one_eq
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.pairingMatrix_apply



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.TB (perpVec)
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.MvPoly GlobalTheory.GridSize
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.Harm
namespace _root_.GlobalTheory.Harm
theorem _root_.solution (v w : Fin n → E) :
    _root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 (_root_.GlobalTheory.Harm.conjVec E n v) (_root_.GlobalTheory.Harm.conjVec E n w)
      = _root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 w v := by
  simp only [_root_.GlobalTheory.DualFamily.herm_one_eq, _root_.GlobalTheory.Harm.conjVec_apply,
    _root_.GlobalTheory.TraceDualMin.cc_cc]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _
end _root_.GlobalTheory.Harm
end GlobalTheory.Harm
