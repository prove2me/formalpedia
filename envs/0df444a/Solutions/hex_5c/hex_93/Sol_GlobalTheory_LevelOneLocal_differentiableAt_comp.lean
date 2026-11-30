-- Prove2me | solution 1 for GlobalTheory.LevelOneLocal.differentiableAt_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:33:57.080362+00:00
-- url     : https://prove2.me/submissions/825e8600-5127-4a59-bfe0-66d569a865a4

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_a6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinWronskianNeZeroStatement
import Definitions.hex_e5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JInvariantEqualSl2OrbitStatement
import Definitions.hex_84.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EllipticPointsStabilizerStatement
import Definitions.hex_b6.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelOneSimpleZeroFormAtPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.LevelOneLocal
namespace GlobalTheory.LevelOneLocal
theorem _root_.solution {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    DifferentiableAt ℂ (f ∘ ofComplex) τ :=
  mdifferentiableAt_iff.mp (hf τ)
end GlobalTheory.LevelOneLocal
