-- Prove2me | solution 1 for GlobalTheory.T.mem_idempotent_complement_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:33:45.154827+00:00
-- url     : https://prove2.me/submissions/5bea88b9-6104-4fe0-8400-34bf42606bb7

import Mathlib
import Definitions.hex_d2.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIff
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_53.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIdempotentComplementIffStatement
import Theorems.hex_ac.hex_c3.Thm_GlobalTheory_CompanionTheory_CompIdeal_mem_compI_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Type} [CommRing S] (P : Ideal S), P.IsPrime → ∀ x : S, x ∈ compI P ↔ ∃ e, IsIdempotentElem e ∧ e ∉ P ∧ e * x = 0 := by
  first | exact @GlobalTheory.CompanionTheory.CompIdeal.mem_compI_iff | exact GlobalTheory.CompanionTheory.CompIdeal.mem_compI_iff | (intros; apply GlobalTheory.CompanionTheory.CompIdeal.mem_compI_iff <;> assumption)
end _root_.GlobalTheory.T
