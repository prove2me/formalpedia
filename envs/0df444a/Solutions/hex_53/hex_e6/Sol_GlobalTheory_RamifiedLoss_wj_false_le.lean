-- Prove2me | solution 1 for GlobalTheory.RamifiedLoss.wj_false_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:48:14.672385+00:00
-- url     : https://prove2.me/submissions/e176d227-555e-4d52-bc25-8bd3a1e767c4

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDegreeGapBound
import Definitions.hex_36.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHeightOneIdealIffAdditiveValuationPos
import Definitions.hex_ae.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedTau1NeRamifiedTau2
import Theorems.hex_34.hex_55.Thm_GlobalTheory_RamifiedLoss_eTau_false
import Theorems.hex_05.hex_bb.Thm_GlobalTheory_RamifiedLoss_false_not_thick
import Theorems.hex_63.hex_1a.Thm_GlobalTheory_RamifiedLoss_false_not_top
import Theorems.hex_60.hex_ed.Thm_GlobalTheory_RamifiedLoss_small_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2c.hex_4d.Thm_GlobalTheory_HCEntries_bT_le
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
noncomputable section
open GlobalTheory GlobalTheory.RamifiedLoss
open Formalism.MainNotions.G GlobalTheory.HCEntries GlobalTheory.FockDegreeGap
variable {D : D7} {L : SizeData₂ D}
namespace GlobalTheory.RamifiedLoss
theorem _root_.solution (h : SizesAt L) (P : ParameterChoice' D L) (hx : 2 ≤ L.sc.x) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (t : HH D) : wj D j (tauPl D (false, t)) ≤ 9 / 4 * L.sc.b' := by
  obtain ⟨-, -, -, -, -, -, -, -, hLa, hR, hB, -⟩ := h
  obtain ⟨e1, -, e3⟩ := small_le P hx
  have hb' := b'_pos L
  by_cases ht : t ∈ D.host.TT
  · have a2 := (L.win_top j h1 h2 _ ⟨t, ht⟩ (eTau_false D t)).2
    have a4 := bT_le hLa hR hB ⟨t, ht⟩
    have a6 : L.sc.b' / L.sc.x ≤ L.sc.b' / 2 := div_le_div_of_nonneg_left hb'.le (by norm_num) hx
    linarith
  · have a2 := (L.win_thin j h1 h2 _ ⟨(D.eTau _).2, false_not_top ht, false_not_thick D t⟩).2
    linarith
end GlobalTheory.RamifiedLoss
