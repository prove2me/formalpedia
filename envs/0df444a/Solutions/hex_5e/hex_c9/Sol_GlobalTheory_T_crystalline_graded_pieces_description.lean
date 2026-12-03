-- Prove2me | solution 1 for GlobalTheory.T.crystalline_graded_pieces_description
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:46:17.745167+00:00
-- url     : https://prove2.me/submissions/5697871b-87e3-43f4-a79a-96424d7d3731

import Mathlib
import Definitions.hex_28.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineGradedPiecesDescription
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_3a.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineGradedPiecesDescriptionStatement
import Theorems.hex_fc.hex_48.Thm_GlobalTheory_CompanionTheory_PerfFil_crystalline_filtration_graded_pieces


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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l) (r : ℕ), (∀ z ∈ A.Fil0 r, ∃ w : A.W, z - algebraMap A.W A.Acr0 w * A.dxi0 r ∈ A.Fil0 (r + 1)) ∧ (∀ w : A.W, algebraMap A.W A.Acr0 w * A.dxi0 r ∈ A.Fil0 (r + 1) ↔ w ∈ Ideal.span {A.xi}) ∧ ∀ z ∈ A.Fil0 r, ∃ (N : ℕ) (w : A.W), (l : A.Acr0) ^ N * z = algebraMap A.W A.Acr0 (A.xi ^ r * w) := by
  first | exact @GlobalTheory.CompanionTheory.PerfFil.crystalline_filtration_graded_pieces | exact GlobalTheory.CompanionTheory.PerfFil.crystalline_filtration_graded_pieces | (intros; apply GlobalTheory.CompanionTheory.PerfFil.crystalline_filtration_graded_pieces <;> assumption)
end _root_.GlobalTheory.T
