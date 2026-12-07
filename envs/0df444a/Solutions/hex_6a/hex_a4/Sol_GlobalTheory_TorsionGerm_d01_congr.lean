-- Prove2me | solution 1 for GlobalTheory.TorsionGerm.d01_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T19:29:30.197699+00:00
-- url     : https://prove2.me/submissions/2ab5b037-fd7a-4b45-8cf0-722c434b6127

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_9c.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory.TorsionForm
open GlobalTheory GlobalTheory.TorsionGerm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  {τ τ' : E → Matrix (Fin g) (Fin g) ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [SMul ℂ W]
namespace GlobalTheory.TorsionGerm
theorem _root_.solution {f f' : V → W} {P : V} (hf : f =ᶠ[𝓝 P] f') (v : V) :
    d01 f P v = d01 f' P v := by
  unfold d01; rw [hf.fderiv_eq]
end GlobalTheory.TorsionGerm
