-- Prove2me | solution 1 for GlobalTheory.T.tilt_sequence_determined_by_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:07:32.672447+00:00
-- url     : https://prove2.me/submissions/60be6b1d-fd5f-4d48-b432-1df03bd2b71b

import Mathlib
import Definitions.hex_93.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TiltSequenceDeterminedBySharp
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_5e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TiltSequenceDeterminedBySharpStatement
import Theorems.hex_14.hex_8d.Thm_GlobalTheory_CompanionTheory_Untilt_tilt_inj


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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (a b : ℕ → A.A), (∀ i, a (i + 1) ^ l = a i) → (∀ i, b (i + 1) ^ l = b i) → (∀ i, A.sharp (a i) = A.sharp (b i)) → a = b := by
  first | exact @GlobalTheory.CompanionTheory.Untilt.tilt_inj | exact GlobalTheory.CompanionTheory.Untilt.tilt_inj | (intros; apply GlobalTheory.CompanionTheory.Untilt.tilt_inj <;> assumption)
end _root_.GlobalTheory.T
