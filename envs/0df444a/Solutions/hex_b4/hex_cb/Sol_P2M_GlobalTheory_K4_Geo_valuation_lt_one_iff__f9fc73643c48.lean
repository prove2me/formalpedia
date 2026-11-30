-- Prove2me | solution 1 for P2M_GlobalTheory_K4_Geo_valuation_lt_one_iff__f9fc73643c48
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:15:07.636162+00:00
-- url     : https://prove2.me/submissions/f46744d3-bce0-4630-ae27-14a41e26487b

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixingSubgroupOfIntermediateFieldProperties
import Theorems.hex_ff.hex_a9.Thm_GlobalTheory_KCoh_fam_apply
import Theorems.hex_1b.hex_51.Thm_GlobalTheory_KCoh_ptw_apply
import Theorems.hex_8c.hex_6f.Thm_GlobalTheory_KCoh_pull_apply
import Theorems.hex_c8.hex_06.Thm_GlobalTheory_KCoh_sh_apply
import Theorems.hex_55.hex_ab.Thm_GlobalTheory_KCoh_tw_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KCoh.fam_apply
attribute [local simp] GlobalTheory.KCoh.ptw_apply
attribute [local simp] GlobalTheory.KCoh.pull_apply
attribute [local simp] GlobalTheory.KCoh.sh_apply
attribute [local simp] GlobalTheory.KCoh.tw_apply



set_option autoImplicit false
open GlobalTheory.KCoh Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.Geo
open Topology GlobalTheory.NeedB
namespace GlobalTheory.K4.Geo
theorem _root_.solution {Ω : Type} [Field Ω] (B : ValuationSubring Ω) (y : Ω) :
    B.valuation y < 1 ↔ y = 0 ∨ y⁻¹ ∉ B := by
  by_cases hy : y = 0
  · simp [hy]
  · have h0 : B.valuation y ≠ 0 := by simpa using hy
    rw [← B.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 h0)]
    simp [hy, not_le]
end GlobalTheory.K4.Geo
