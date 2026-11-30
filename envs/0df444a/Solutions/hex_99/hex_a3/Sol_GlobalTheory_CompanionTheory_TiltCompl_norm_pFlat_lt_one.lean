-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TiltCompl.norm_pFlat_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:13.354871+00:00
-- url     : https://prove2.me/submissions/92bfe06e-f5f4-4e50-b829-f2e85f3c258d

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_5f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingAdicCompletePrimeRegular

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TiltCompl
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TiltCompl
theorem _root_.solution : ‖pFlat l‖ < 1 := by
  rw [preTilt_norm_def, coe_untilt_pFlat]
  exact IsPerfectoidField.norm_natCast_lt_one
end GlobalTheory.CompanionTheory.TiltCompl
