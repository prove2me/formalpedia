-- Prove2me | solution 1 for P2M_GlobalTheory_T_isUnit_of_isUnit_sharp__e4f9c522e85d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:05:14.208585+00:00
-- url     : https://prove2.me/submissions/d85d64ef-b2ab-4cc2-83bd-59f2f0490879

import Mathlib
import Definitions.hex_bc.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfIsUnitSharp
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_ed.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfIsUnitSharpStatement
import Theorems.hex_91.hex_93.Thm_GlobalTheory_CompanionTheory_Untilt_isUnit_of_isUnit_sharp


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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (a : A.A), IsUnit (A.sharp a) → IsUnit a := by
  first | exact @GlobalTheory.CompanionTheory.Untilt.isUnit_of_isUnit_sharp | exact GlobalTheory.CompanionTheory.Untilt.isUnit_of_isUnit_sharp | (intros; apply GlobalTheory.CompanionTheory.Untilt.isUnit_of_isUnit_sharp <;> assumption)
end _root_.GlobalTheory.T
