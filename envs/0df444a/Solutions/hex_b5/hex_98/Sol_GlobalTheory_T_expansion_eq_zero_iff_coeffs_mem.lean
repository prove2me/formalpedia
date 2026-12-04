-- Prove2me | solution 1 for GlobalTheory.T.expansion_eq_zero_iff_coeffs_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T19:04:59.662213+00:00
-- url     : https://prove2.me/submissions/0e2b62bb-c176-4150-8dc8-35ccb1511963

import Mathlib
import Definitions.hex_c9.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionEqZeroIffCoeffsMem
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_9c.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionEqZeroIffCoeffsMemStatement
import Theorems.hex_30.hex_3b.Thm_GlobalTheory_CompanionTheory_ExpandKer_expand_eq_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (c : ℕ →₀ A.A), A.expand c = 0 ↔ ∀ k, c k ∈ Ideal.span {A.pi ^ l} := by
  first | exact @GlobalTheory.CompanionTheory.ExpandKer.expand_eq_zero_iff | exact GlobalTheory.CompanionTheory.ExpandKer.expand_eq_zero_iff | (intros; apply GlobalTheory.CompanionTheory.ExpandKer.expand_eq_zero_iff <;> assumption)
end _root_.GlobalTheory.T
