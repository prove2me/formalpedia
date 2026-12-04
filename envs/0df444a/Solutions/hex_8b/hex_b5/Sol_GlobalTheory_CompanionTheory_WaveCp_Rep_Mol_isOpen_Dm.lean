-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.isOpen_Dm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:55:47.360882+00:00
-- url     : https://prove2.me/submissions/67620312-7914-4688-9ebc-7fc98d9b930a

import Mathlib
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
import Definitions.hex_1b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LdpContDiffOn
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_48.hex_79.Thm_GlobalTheory_CompanionTheory_KerUniq_isOpen_GLs
import Theorems.hex_47.hex_10.Thm_GlobalTheory_CompanionTheory_RCalc_isOpen_GLs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
theorem _root_.solution : IsOpen (Dm n) := GlobalTheory.CompanionTheory.RCalc.isOpen_GLs.prod GlobalTheory.CompanionTheory.RCalc.isOpen_GLs
end GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
