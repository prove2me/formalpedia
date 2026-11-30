-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:14:32.416304+00:00
-- url     : https://prove2.me/submissions/acf24afe-83a5-4f59-a4ac-dbf18fc1c317

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Theorems.hex_59.hex_89.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_tauC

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
    ContDiffOn ℝ ∞ (fun b => (τ b i j).im) B :=
  Complex.imCLM.contDiff.comp_contDiffOn ((contDiffOn_tauC hτ i j).restrict_scalars ℝ)
end GlobalTheory.SuperconnSmooth
