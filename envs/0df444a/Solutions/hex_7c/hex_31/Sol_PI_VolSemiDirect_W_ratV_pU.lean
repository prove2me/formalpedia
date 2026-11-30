-- Prove2me | solution 1 for PI.VolSemiDirect.W.ratV_pU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:36.76743+00:00
-- url     : https://prove2.me/submissions/62054b0c-09a0-4efd-8df5-bd7b8a0b752e

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
import Theorems.hex_e3.hex_41.Thm_P2M_PI_VolSemiDirect_W_ratV_add__4ac2373f6299
import Theorems.hex_a6.hex_78.Thm_PI_VolSemiDirect_W_ratV_pX
import Theorems.hex_ee.hex_bb.Thm_PI_VolSemiDirect_W_ratV_pXv
import Theorems.hex_bf.hex_a2.Thm_PI_VolSemiDirect_W_ratV_pz
import Theorems.hex_7b.hex_c5.Thm_PI_VolSemiDirect_W_PG_Dat_pU_apply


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
    (datR R σ J P T).pU (ratV (F := F) R v) = ratV (F := F) R ((datE σ J P T).pU v) := by
  rw [PG.Dat.pU_apply, PG.Dat.pU_apply, ratV_pX, ratV_pXv, ratV_pz, ratV_add', ratV_add']
end PI.VolSemiDirect.W
