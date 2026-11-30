-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_imPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:25:32.718146+00:00
-- url     : https://prove2.me/submissions/6e469559-da6b-4dab-b24b-8cb15c42ecff

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Theorems.hex_93.hex_11.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_ofReal
import Theorems.hex_b4.hex_a4.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_im

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) (i j : Fin g) :
    ContDiffOn ℝ ∞ (fun b => imPart τ b i j) B :=
  contDiffOn_ofReal (contDiffOn_im hτ i j)
end GlobalTheory.SuperconnSmooth
