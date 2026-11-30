-- Prove2me | solution 1 for GlobalTheory.PeterssonRigid.map_Gm_isHermitian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:45.118819+00:00
-- url     : https://prove2.me/submissions/c1d93eaa-c9cb-4d6a-bc18-ec8f3bb5f99e

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.PeterssonRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.PeterssonRigid
theorem _root_.solution {r : ℕ} (X : Data E r) (τ : E →+* ℂ) : (X.Gm.map τ).IsHermitian := by
  ext a b
  rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply, ← X.Gm_herm b a]
  exact (IsCMField.complexEmbedding_complexConj E τ _).symm
end GlobalTheory.PeterssonRigid
