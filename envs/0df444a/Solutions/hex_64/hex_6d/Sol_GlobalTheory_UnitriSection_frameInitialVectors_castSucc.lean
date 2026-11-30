-- Prove2me | solution 1 for GlobalTheory.UnitriSection.frameInitialVectors_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:18:37.478651+00:00
-- url     : https://prove2.me/submissions/1be5ab45-a064-4934-8c6a-7a28fb838700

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
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) (T : F)
variable {R σ J P T}
namespace GlobalTheory.UnitriSection
theorem _root_.solution (i : Fin r) : F0 P (Fin.castSucc i) = P.e i := by simp [F0]
end GlobalTheory.UnitriSection
