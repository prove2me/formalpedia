-- Prove2me | solution 1 for GlobalTheory.UPel.HT.EtaleLie.fst_spMap_epsScaleR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:40:27.453765+00:00
-- url     : https://prove2.me/submissions/ec4cf6ef-040e-42f6-b7af-bf3de74f4c42

import Mathlib
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueTangentLift
import Definitions.hex_ca.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLieConditionsOfEtaleGaloisQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.EtaleLie
variable {S : Scheme.{0}}
namespace GlobalTheory.UPel.HT.EtaleLie
theorem _root_.solution {R' : Type} [CommRing R'] (c : R') :
    spMap (TrivSqZeroExt.fstHom R' R' R').toRingHom ≫ spMap (epsScaleR c) =
      spMap (TrivSqZeroExt.fstHom R' R' R').toRingHom := by
  show Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun r => TrivSqZeroExt.fst_map _ r
end GlobalTheory.UPel.HT.EtaleLie
