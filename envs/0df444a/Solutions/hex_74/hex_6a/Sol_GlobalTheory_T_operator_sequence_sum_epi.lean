-- Prove2me | solution 1 for GlobalTheory.T.operator_sequence_sum_epi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:00:53.195883+00:00
-- url     : https://prove2.me/submissions/696cb795-1128-4fe5-9be8-87b1dd2c4a2c

import Mathlib
import Definitions.hex_03.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OperatorSequenceSumEpi
import Mathlib
import Definitions.hex_4d.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerSCShortExact
import Definitions.hex_62.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OperatorSequenceSumEpiStatement
import Theorems.hex_fb.hex_cb.Thm_GlobalTheory_CompanionTheory_GE_KerSeq_epi_sumMap_of_opSeq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules} {T : Fin k → ∀ e, M e ⟶ M (e + 1)} {d : ℕ}, OpSeq k M T d → ∀ e, Epi (KerSeq.sumMap T d e) := by
  first | exact @GlobalTheory.CompanionTheory.GE.KerSeq.epi_sumMap_of_opSeq | exact GlobalTheory.CompanionTheory.GE.KerSeq.epi_sumMap_of_opSeq | (intros; apply GlobalTheory.CompanionTheory.GE.KerSeq.epi_sumMap_of_opSeq <;> assumption)
end _root_.GlobalTheory.T
