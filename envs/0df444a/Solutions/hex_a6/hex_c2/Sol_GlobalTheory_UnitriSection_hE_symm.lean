-- Prove2me | solution 1 for GlobalTheory.UnitriSection.hE_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:31:12.017022+00:00
-- url     : https://prove2.me/submissions/52742ed5-b35d-4916-9af9-c764d521573d

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_8c.hex_11.Thm_GlobalTheory_UnitriSection_hf_symm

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
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (x y : Fin n → E) :
    σ (hE σ J x y) = hE σ J y x :=
  hf_symm (σ : E →+* E) J hσ hJ.1 x y
end GlobalTheory.UnitriSection
