-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GE.Extend.isClosed_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:46:19.36748+00:00
-- url     : https://prove2.me/submissions/f8a0c67f-53f4-4d70-86a9-3b5894f692c2

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCover
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_af.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Extend
namespace GlobalTheory.CompanionTheory.GE.Extend
theorem _root_.solution {A : Type} [CommRing A] [IsNoetherianRing A] {X : Scheme.{0}}
    [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (O : X.Opens) :
    letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩
    ∀ T : (O : Scheme.{0}).IdealSheafData,
      IsProper (T.subschemeι ≫ ((O : Scheme.{0}) ↘ Spec (.of A))) →
      IsClosed (O.ι '' (T.support : Set (O : Scheme.{0}))) := by
  letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩
  intro T hT
  have e : T.subschemeι ≫ ((O : Scheme.{0}) ↘ Spec (.of A)) =
      (T.subschemeι ≫ O.ι) ≫ (X ↘ Spec (.of A)) := by
    rw [Category.assoc]; rfl
  haveI : UniversallyClosed ((T.subschemeι ≫ O.ι) ≫ (X ↘ Spec (.of A))) := by
    rw [← e]; infer_instance
  haveI : UniversallyClosed (T.subschemeι ≫ O.ι) :=
    UniversallyClosed.of_comp_of_isSeparated _ (X ↘ Spec (.of A))
  have hc : IsClosed (Set.range (T.subschemeι ≫ O.ι)) :=
    (T.subschemeι ≫ O.ι).isClosedMap.isClosed_range
  have hr : Set.range (T.subschemeι ≫ O.ι) = O.ι '' (T.support : Set (O : Scheme.{0})) := by
    rw [← T.range_subschemeι, ← Set.range_comp]
    rfl
  rwa [hr] at hc
end GlobalTheory.CompanionTheory.GE.Extend
