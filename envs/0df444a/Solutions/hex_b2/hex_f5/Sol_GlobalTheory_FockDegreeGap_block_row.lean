-- Prove2me | solution 1 for GlobalTheory.FockDegreeGap.block_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:27:46.571617+00:00
-- url     : https://prove2.me/submissions/2b0766bc-6851-48da-8743-404ddd6917f2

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
import Theorems.hex_4f.hex_e9.Thm_Formalism_BasicNotions_RowWeightLemmas_block_decomp
import Theorems.hex_97.hex_e6.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_block
import Theorems.hex_fc.hex_a9.Thm_Formalism_BasicNotions_RowWeightLemmas_nuRow_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (L : SizeData₂ D) (u : D.what₂.Word) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) (r : ℕ)
    (hk : D.R.k ≤ r) (hr : r < D.R.N i) : |nuRow D u (i + 1) τ r - 0| ≤ 2 * L.etaSz := by
  have h0 := RowWeightLemmas.nuRow_pos D u i hi τ r hr
  rw [sub_zero, abs_of_pos h0]
  obtain ⟨q, s, hq, hs, rfl⟩ := RowWeightLemmas.block_decomp D.R i r hk hr
  rw [RowWeightLemmas.nuRow_block D u i hi τ q s hq hs, D.hcW_e]
  have a1 := abs_le.1 (L.be_close τ ⟨i, hi⟩ ⟨i, hi⟩)
  have a2 := abs_le.1 (L.be_close τ ⟨i, hi⟩ ⟨q, by omega⟩)
  have a3 : (q : ℝ) ≤ i := by exact_mod_cast hq.le
  have a4 : (0 : ℝ) ≤ ((i : ℝ) - q) * ((D.R.t : ℝ) + 1) := mul_nonneg (by linarith) (by positivity)
  push_cast at a1 a2 ⊢
  linarith [a1.1, a2.2]
end GlobalTheory.FockDegreeGap
