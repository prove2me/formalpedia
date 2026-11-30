-- Prove2me | solution 1 for GlobalTheory.FormalAlg.Charts.projective_D_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:40:49.419291+00:00
-- url     : https://prove2.me/submissions/703d2295-8b66-4e57-ba3a-4c00214b2051

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Theorems.hex_2a.hex_02.Thm_GlobalTheory_FormalAlg_Charts_projective_not_isUnit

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.FormalAlg
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
  {β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left} {n : ℕ}
open GlobalTheory.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
namespace GlobalTheory.FormalAlg
namespace Charts
theorem _root_.solution (R : Type) [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    (Charts.projective R I 1).D 0 0 ≠ (Charts.projective R I 1).D 0 1 := by

  intro h
  apply Charts.projective_not_isUnit R I hI 0
  show IsUnit (ratio (R ⧸ I ^ (0 + 1)) 1 0 1)
  exact ⟨ratioUnit (chart (R ⧸ I ^ (0 + 1)) 1 0) 0 1 le_rfl h.le, val_ratioUnit⟩
end Charts
end GlobalTheory.FormalAlg
