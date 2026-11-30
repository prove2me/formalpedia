-- Prove2me | solution 1 for GlobalTheory.ProjSpace.isProjOver_pullback_str
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:37.681268+00:00
-- url     : https://prove2.me/submissions/d80b5b21-24f6-4b9b-bb27-c4ab4c4d969c

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Theorems.hex_3e.hex_3f.Thm_GlobalTheory_ProjSpace_isProjOver_pspace_str
import Theorems.hex_ee.hex_49.Thm_GlobalTheory_ProjSpace_isProjOver_of_isPullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory GlobalTheory.ProjSpace
namespace GlobalTheory.ProjSpace
theorem _root_.solution (R : Type) [CommRing R] (N M : ℕ) :
    IsProjOver (pullback.fst (PSpace.str R N) (PSpace.str R M) ≫ PSpace.str R N) :=
  isProjOver_of_isPullback (IsPullback.of_hasPullback _ _) (isProjOver_pspace_str R N)
    (isProjOver_pspace_str R M)
end GlobalTheory.ProjSpace
