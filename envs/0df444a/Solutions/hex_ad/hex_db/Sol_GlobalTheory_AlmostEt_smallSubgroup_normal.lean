-- Prove2me | solution 1 for GlobalTheory.AlmostEt.smallSubgroup_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:15:55.00711+00:00
-- url     : https://prove2.me/submissions/590bc8ca-ec66-4f5b-92cf-5616254eaf5e

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_71.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormalSubgroupNotMovesUniformBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
variable {L : Type} [Field L] {G : Type} [Group G] [MulSemiringAction G L]
namespace GlobalTheory.AlmostEt
theorem _root_.solution (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x) :
    (smallSubgroup v hv).Normal := by
  constructor
  intro σ hσ g
  change ¬ Moves v ⊤ σ at hσ
  change ¬ Moves v ⊤ (g * σ * g⁻¹)
  rw [not_moves_top_iff] at hσ ⊢
  obtain ⟨r, hr, h1⟩ := hσ
  refine ⟨r, hr, fun x hx => ?_⟩
  have hy : v (g⁻¹ • x) ≤ 1 := by rw [hv]; exact hx
  have e : (g * σ * g⁻¹) • x - x = g • (σ • (g⁻¹ • x) - g⁻¹ • x) := by
    rw [smul_sub, mul_smul, mul_smul, smul_inv_smul]
  rw [e, hv]
  exact h1 _ hy
end GlobalTheory.AlmostEt
