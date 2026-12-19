-- Prove2me | solution 1 for GlobalTheory.T.exists_socle_segment_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:43:38.421955+00:00
-- url     : https://prove2.me/submissions/3fec706b-bfeb-403f-b52e-0b8f6efce39a

import Mathlib
import Definitions.hex_e5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSocleSegmentProduct
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_0f.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSocleSegmentProductStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fa.hex_fe.Thm_GlobalTheory_CompanionTheory_SegSocle_exists_isSocle_prodIrr_dec
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (Δ : Segment k) {N : ℕ} (hd : ∑ a, (dec Δ a).1 = N), ∃ τ : IrrRep (GL (Fin N) k), IsSocle τ.ρ (prodIrr (dec Δ) hd) := by
  first | exact @GlobalTheory.CompanionTheory.SegSocle.exists_isSocle_prodIrr_dec | exact GlobalTheory.CompanionTheory.SegSocle.exists_isSocle_prodIrr_dec | (intros; apply GlobalTheory.CompanionTheory.SegSocle.exists_isSocle_prodIrr_dec <;> assumption)
end _root_.GlobalTheory.T
