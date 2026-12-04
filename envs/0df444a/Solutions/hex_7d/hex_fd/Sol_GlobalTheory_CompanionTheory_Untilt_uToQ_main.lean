-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Untilt.uToQ_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:34:02.313519+00:00
-- url     : https://prove2.me/submissions/bbd8d092-d300-489d-a883-649e16876601

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_84.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFiltrationGeneratedByDividedXiStatement
import Definitions.hex_03.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapsSurjectiveWithKernels
import Theorems.hex_bd.hex_6d.Thm_GlobalTheory_CompanionTheory_Untilt_uToQ_surjective
import Theorems.hex_1b.hex_d8.Thm_GlobalTheory_CompanionTheory_Untilt_ker_uToQ
import Theorems.hex_db.hex_25.Thm_GlobalTheory_CompanionTheory_Untilt_uToPQ_surjective
import Theorems.hex_56.hex_ad.Thm_GlobalTheory_CompanionTheory_Untilt_ker_uToPQ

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Untilt
namespace GlobalTheory.CompanionTheory.Untilt
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (n : ℕ), Function.Surjective (A.uToQ n) ∧
    RingHom.ker (A.uToQ n) = Ideal.span {(l : A.U) ^ n} ∧ Function.Surjective (A.uToPQ n) ∧
    (n ≠ 0 → RingHom.ker (A.uToPQ n) = Ideal.span {(l : A.U)}) :=
  fun A n => ⟨uToQ_surjective A n, ker_uToQ A n, uToPQ_surjective A n, fun hn => ker_uToPQ A hn⟩
end GlobalTheory.CompanionTheory.Untilt
