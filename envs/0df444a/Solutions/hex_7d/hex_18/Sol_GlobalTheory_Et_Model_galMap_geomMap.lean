-- Prove2me | solution 1 for GlobalTheory.Et.Model.galMap_geomMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:04.076054+00:00
-- url     : https://prove2.me/submissions/a4cfe585-3267-4a79-bc98-3c938395b7a8

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_83.hex_be.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CohomZeroEquivContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.Model
variable {k : Type} [Field k] (Ω : Type) [Field Ω] [Algebra k Ω]
namespace GlobalTheory.Et.Model
theorem _root_.solution {X Y : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k))
    (u : X ⟶ Y) (hu : u ≫ q = p) (σ : Ω ≃ₐ[k] Ω) :
    galMap Ω p σ ≫ geomMap Ω p u hu = geomMap Ω p u hu ≫ galMap Ω q σ := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, galMap_fst, geomMap, pullback.lift_fst, ← Category.assoc, galMap_fst]
  · rw [Category.assoc, Category.assoc, galMap_snd, geomMap, pullback.lift_snd, pullback.lift_snd_assoc, galMap_snd]
end GlobalTheory.Et.Model
