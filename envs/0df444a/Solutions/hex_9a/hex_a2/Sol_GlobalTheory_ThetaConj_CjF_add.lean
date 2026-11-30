-- Prove2me | solution 1 for GlobalTheory.ThetaConj.CjF.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:50:16.491066+00:00
-- url     : https://prove2.me/submissions/83d9057b-07dc-48d0-aab3-7d4a18bc7421

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Theorems.hex_62.hex_bf.Thm_GlobalTheory_ThetaConj_cj_add
import Theorems.hex_8b.hex_75.Thm_GlobalTheory_ThetaConj_taylor_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj
namespace GlobalTheory.ThetaConj
namespace CjF
theorem _root_.solution {D : D7} {N N' : ℕ} {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
    {F F' G G' : VC D N N' → ℂ} (h : CjF D M ρ F F') (h' : CjF D M ρ G G') :
    CjF D M ρ (F + G) (F' + G') :=
  ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun α => by
    rw [taylor_add D h.1 h'.1, taylor_add D h.2.1 h'.2.1, cj_add ρ (h.2.2 α).1 (h'.2.2 α).1,
      (h.2.2 α).2, (h'.2.2 α).2]
    exact ⟨add_mem (h.2.2 α).1 (h'.2.2 α).1, rfl⟩⟩
end CjF
end GlobalTheory.ThetaConj
