-- Prove2me | solution 1 for CrystallineSemistableComparison.GeoC.galMap_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:41:09.813162+00:00
-- url     : https://prove2.me/submissions/f7822eb1-145a-4c2c-97d0-c01f0c2254ed

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_ExistsGalMapApply
import Definitions.hex_43.hex_02.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_IsOpenConnectedComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace
open CrystallineSemistableComparison CrystallineSemistableComparison.GeoC
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {X : Scheme.{0}} (p : X ⟶ Spec (CommRingCat.of k))
namespace CrystallineSemistableComparison.GeoC
theorem _root_.solution (σ τ : Ω ≃ₐ[k] Ω) (y : GlobalTheory.Et.geom Ω p) :
    GlobalTheory.Et.galMap Ω p (σ * τ) y = GlobalTheory.Et.galMap Ω p τ (GlobalTheory.Et.galMap Ω p σ y) := by
  rw [GlobalTheory.EtC.galMap_mul, Scheme.Hom.comp_apply]
end CrystallineSemistableComparison.GeoC
