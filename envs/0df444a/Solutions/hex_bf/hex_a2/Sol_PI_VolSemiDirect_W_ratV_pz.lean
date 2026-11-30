-- Prove2me | solution 1 for PI.VolSemiDirect.W.ratV_pz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:32:03.455635+00:00
-- url     : https://prove2.me/submissions/b932e872-0496-4e99-99c8-efec7d8245b0

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Theorems.hex_29.hex_e6.Thm_PI_VolSemiDirect_W_PG_Dat_pz_apply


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
theorem _root_.solution (v : Fin M → E) :
    (datR R σ J P T).pz (ratV (F := F) R v) = ratV (F := F) R ((datE σ J P T).pz v) := by
  rw [PG.Dat.pz_apply, PG.Dat.pz_apply]
  show (inclR (F := F) R ((algebraMap F E (-T))⁻¹) * hR R σ J (ratV (F := F) R P.z)
      (ratV (F := F) R v)) • ratV (F := F) R P.z =
    ratV (F := F) R (((algebraMap F E (-T))⁻¹ * hE σ J P.z v) • P.z)
  simp only [hR_ratV]
  funext i
  simp [ratV, map_mul]
end PI.VolSemiDirect.W
