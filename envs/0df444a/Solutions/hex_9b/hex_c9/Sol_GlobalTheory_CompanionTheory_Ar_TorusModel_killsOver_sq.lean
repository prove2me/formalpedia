-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TorusModel.killsOver_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:56:21.753686+00:00
-- url     : https://prove2.me/submissions/b1844d76-b06d-4d84-8830-0a03a57335ec

import Mathlib
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TorusModel
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
namespace GlobalTheory.CompanionTheory.Ar.TorusModel
theorem _root_.solution {B : Type} [CommRing B] (b : Sp B ⟶ S) :
    KillsOver (𝟙 (splitTorus S X) * 𝟙 (splitTorus S X)) (nsmulAddMonoidHom (α := X) 2).range b := by
  intro A _ g t ht
  rw [MonObj.comp_mul, Category.comp_id]
  refine charVal_ext fun χ => ?_
  rw [charVal_mul, ← charVal_add, charVal_one]
  exact ht _ ⟨χ, two_nsmul χ⟩
end GlobalTheory.CompanionTheory.Ar.TorusModel
