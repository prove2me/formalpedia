-- Prove2me | solution 1 for GlobalTheory.LatVecPair.isLattice_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:59:56.829951+00:00
-- url     : https://prove2.me/submissions/cda75216-8522-45df-b75c-551003f7869e

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatVecPair
theorem _root_.solution {n m : ℕ} (Λ : Submodule (𝓞 E) (Fin n → E)) (hΛ : Submodule.IsLattice E Λ)
    (f : (Fin n → E) →ₗ[E] (Fin m → E)) (hf : Function.Surjective f) :
    Submodule.IsLattice E (Λ.map (f.restrictScalars (𝓞 E))) := by
  refine ⟨hΛ.fg.map _, ?_⟩
  have hc : ((Λ.map (f.restrictScalars (𝓞 E)) : Submodule (𝓞 E) (Fin m → E)) : Set (Fin m → E)) =
      f '' (Λ : Set (Fin n → E)) := Submodule.map_coe _ _
  rw [hc, Submodule.span_image, hΛ.span_eq_top, Submodule.map_top, LinearMap.range_eq_top.mpr hf]
end GlobalTheory.LatVecPair
