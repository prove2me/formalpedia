-- Prove2me | solution 1 for PI.VolSemiDirect.W.lin_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:33:50.39956+00:00
-- url     : https://prove2.me/submissions/4d2fed24-b691-4797-9f6d-9eb68e05076a

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Theorems.hex_57.hex_57.Thm_P2M_PI_VolSemiDirect_W_ratV_mulVec__e4387b78907c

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
theorem _root_.solution (g : HA R σ J) (γ : GL (Fin M) E)
    (hγ : Formalism.UG.bc (inclR (F := F) R) γ = (g : HR R σ J).1) (x : Fin M → E) :
    lin R σ J g (ratV (F := F) R x) = ratV (F := F) R ((γ : Matrix (Fin M) (Fin M) E) *ᵥ x) := by
  rw [ratV_mulVec']
  show (((g : HR R σ J).1 : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E)) *ᵥ _ = _
  rw [← hγ]
  rfl
end PI.VolSemiDirect.W
