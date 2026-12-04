-- Prove2me | solution 1 for GlobalTheory.PerpInst.form_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:26:27.160735+00:00
-- url     : https://prove2.me/submissions/7d78ec37-eac9-4275-93eb-a46043bcee7f

import Mathlib
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_24.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianSpacesSameSignatureIsometricStatement
import Definitions.hex_7d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDualStatement
import Definitions.hex_80.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitVectorOrthogonalInstanceRankThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean GlobalTheory.AutInhab
noncomputable section
open GlobalTheory GlobalTheory.PerpInst
namespace GlobalTheory.PerpInst
theorem _root_.solution {E : Type} [Field E] [StarRing E] {n : ℕ} (J G : Matrix (Fin n) (Fin n) E)
    (y x : Fin n → E) : star (G *ᵥ y) ⬝ᵥ (J *ᵥ (G *ᵥ x)) = star y ⬝ᵥ ((Gᴴ * J * G) *ᵥ x) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
end GlobalTheory.PerpInst
