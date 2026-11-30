-- Prove2me | solution 1 for GlobalTheory.FrameModel.mulVec_incl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:13:12.48449+00:00
-- url     : https://prove2.me/submissions/531c6e0d-6f0e-44b8-be27-f28bb7d059bf

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_54.hex_27.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuotientEigenDifference
import Definitions.hex_a2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanValuationSubringIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix
open GlobalTheory GlobalTheory.FrameModel
variable {C : Type} [Field C] (v : Valuation C NNReal) {O : Type} [CommRing O] [Algebra O C]
namespace GlobalTheory.FrameModel
theorem _root_.solution {h k : ℕ} (X : Matrix (Fin k) (Fin h) O) (t : Fin h → O) :
    X.map (algebraMap O C) *ᵥ incl C h t = incl C k (X *ᵥ t) := by
  funext i
  show _ = algebraMap O C ((X *ᵥ t) i)
  rw [RingHom.map_mulVec]
  rfl
end GlobalTheory.FrameModel
