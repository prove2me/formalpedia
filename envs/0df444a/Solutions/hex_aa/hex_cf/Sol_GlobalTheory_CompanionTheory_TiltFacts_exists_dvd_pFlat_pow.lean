-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiltFacts.exists_dvd_pFlat_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:40.108245+00:00
-- url     : https://prove2.me/submissions/34bb41af-0d69-4a6c-b66c-145ff5978b9c

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Definitions.hex_e0.hex_36.Def_GroundTheory_PAdicHodge_KerTheta
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_5e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingFacts
import Theorems.hex_69.hex_02.Thm_GlobalTheory_CompanionTheory_TiltFacts_norm_pFlat_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiltFacts
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TiltFacts
theorem _root_.solution (a : CrystallineSemistableComparison.Ob l) (ha : a ≠ 0) : ∃ M : ℕ, a ∣ pFlat l ^ M := by
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ha) (norm_pFlat_lt_one l)
  refine ⟨M, preTilt_dvd_iff_norm_le.2 ?_⟩
  rw [norm_pow]
  exact hM.le
end GlobalTheory.CompanionTheory.TiltFacts
