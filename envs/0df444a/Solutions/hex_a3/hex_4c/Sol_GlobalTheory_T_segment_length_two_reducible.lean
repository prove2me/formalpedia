-- Prove2me | solution 1 for GlobalTheory.T.segment_length_two_reducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:54:37.907199+00:00
-- url     : https://prove2.me/submissions/b42a59db-20d3-4645-bed2-4fc96408f993

import Mathlib
import Definitions.hex_0e.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoReducible
import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_54.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoReducibleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_0d.hex_37.Thm_GlobalTheory_CompanionTheory_BZReducible_cusp_times_nu_reducible
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (d : ℕ), 0 < d →
    ∀ σ : IrrRep (GL (Fin d) k), IsCuspidal σ.ρ →
      ¬ (multiProd (GlobalTheory.Published.consecBlocks 2 d) (segTerm σ.ρ 2)).IsIrreducible := by
  first | exact @GlobalTheory.CompanionTheory.BZReducible.cusp_times_nu_reducible | exact GlobalTheory.CompanionTheory.BZReducible.cusp_times_nu_reducible | (intros; apply GlobalTheory.CompanionTheory.BZReducible.cusp_times_nu_reducible <;> assumption)
end _root_.GlobalTheory.T
