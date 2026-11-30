-- Prove2me | solution 1 for GlobalTheory.UnitriSection.unitriangularColumnEichlerMatrix_initialVectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:56:20.780169+00:00
-- url     : https://prove2.me/submissions/f980af71-0137-4126-9179-21a690ba8715

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_a3.hex_89.Thm_GlobalTheory_UnitriSection_eich_mulVec
import Theorems.hex_12.hex_9e.Thm_GlobalTheory_UnitriSection_yv_perp
import Theorems.hex_25.hex_16.Thm_GlobalTheory_UnitriSection_unitriangularEichlerSecondVector_initialVectors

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
variable (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)
namespace GlobalTheory.UnitriSection
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (b c : Fin (r + 1)) :
    Mb R σ J P T x b *ᵥ ratV (F := F) R (F0 P c) =
      ratV (F := F) R (F0 P c) + (if c = b then yv R P x b else 0) := by
  rw [Mb, eich_mulVec, yv_perp x hP, unitriangularEichlerSecondVector_initialVectors hσ hJ hP]
  by_cases h : c = b
  · simp [h]
  · simp [h]
end GlobalTheory.UnitriSection
