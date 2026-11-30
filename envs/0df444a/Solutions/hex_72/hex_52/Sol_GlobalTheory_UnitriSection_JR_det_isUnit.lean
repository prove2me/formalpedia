-- Prove2me | solution 1 for GlobalTheory.UnitriSection.JR_det_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:43.900406+00:00
-- url     : https://prove2.me/submissions/630e6f97-c2a8-4b73-b11c-d9327a80c825

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
namespace GlobalTheory.UnitriSection
theorem _root_.solution (hJ : IsHermND σ J) : IsUnit (JR (F := F) R J).det := by
  have h : (JR (F := F) R J).det = inclR (F := F) R J.det := by
    rw [JR, RingHom.map_det]
    rfl
  rw [h]
  exact (isUnit_iff_ne_zero.2 hJ.2).map _
end GlobalTheory.UnitriSection
