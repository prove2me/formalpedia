-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BaseAcris.awayW_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:14.608807+00:00
-- url     : https://prove2.me/submissions/42fa9605-68be-4e83-9dd2-017fc64e8db5

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_75.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingComparisonOfBase
import Theorems.hex_4d.hex_af.Thm_GlobalTheory_CompanionTheory_BaseAcris_comp_invS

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BaseAcris
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace GlobalTheory.CompanionTheory.BaseAcris
theorem _root_.solution (h : IsBase l A) (y : WL l A.A) : awayW A.s (awayW (invS A h) y) = y := by
  rw [← RingHom.comp_apply, ← awayW_comp, comp_invS, awayW_id]; rfl
end GlobalTheory.CompanionTheory.BaseAcris
