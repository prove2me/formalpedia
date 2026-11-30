-- Prove2me | solution 1 for GlobalTheory.GenLimit.isPullback_whiskerRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:29:55.73114+00:00
-- url     : https://prove2.me/submissions/06822826-98a7-467d-a157-dc84abaec30b

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.GenLimit
variable {S : Scheme.{0}} (A : Over S)
namespace GlobalTheory.GenLimit
theorem _root_.solution {T T' : Over S} (a : T' ⟶ T) :
    IsPullback (a ▷ A).left (fst T' A).left (fst T A).left a.left := by
  have h : ∀ T : Over S, IsPullback (snd T A).left (fst T A).left A.hom T.hom := fun T =>
    (IsPullback.of_hasPullback T.hom A.hom).flip
  refine IsPullback.of_right ?_ (congrArg (fun q => q.left) (whiskerRight_fst a A)) (h T)
  rw [Over.w a, show (a ▷ A).left ≫ (snd T A).left = (snd T' A).left from
    congrArg (fun q => q.left) (whiskerRight_snd a A)]
  exact h T'
end GlobalTheory.GenLimit
