-- Prove2me | solution 1 for P2M_PI_VolSemiDirect_W_ratV_mulVec__e4387b78907c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:37:38.453219+00:00
-- url     : https://prove2.me/submissions/28c0b35e-8f41-459d-9968-fab21d47c4e8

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
theorem _root_.solution (Q : Matrix (Fin M) (Fin M) E) (x : Fin M → E) :
    ratV (F := F) R (Q *ᵥ x) = (Q.map (inclR (F := F) R)) *ᵥ ratV (F := F) R x := by
  funext i
  exact RingHom.map_mulVec (inclR (F := F) R) Q x i
end PI.VolSemiDirect.W
