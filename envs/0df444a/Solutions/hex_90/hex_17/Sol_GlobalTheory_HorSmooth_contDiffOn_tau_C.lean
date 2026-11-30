-- Prove2me | solution 1 for GlobalTheory.HorSmooth.contDiffOn_tau_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:50.028799+00:00
-- url     : https://prove2.me/submissions/50bf669d-7b53-47c0-9e96-69c3dd9ae552

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_f1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmooth
import Theorems.hex_94.hex_a0.Thm_GlobalTheory_FlatSmooth_analyticOnNhd_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HorSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.HorSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) (i j : Fin g) :
    ContDiffOn ℂ ∞ (fun b => τ b i j) B :=
  (GlobalTheory.FlatSmooth.analyticOnNhd_of_differentiableOn hτ.1 (hτ.2.1 i j)).contDiffOn hτ.1.uniqueDiffOn
end GlobalTheory.HorSmooth
