-- Prove2me | solution 1 for P2M_PI_VolSemiDirect_W_ratV_sub__400d00d89528
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:43:03.987361+00:00
-- url     : https://prove2.me/submissions/f316a2f3-2e0c-4c60-aa31-c960e9a8b841

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {σ J P T}
variable (R : Type) [CommRing R] [Algebra F R]
namespace PI.VolSemiDirect.W
theorem _root_.solution (x y : Fin M → E) :
    ratV (F := F) R (x - y) = ratV (F := F) R x - ratV (F := F) R y := by
  funext i; simp [ratV]
end PI.VolSemiDirect.W
