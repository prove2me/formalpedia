-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.notMem_E0Set_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:50:26.967+00:00
-- url     : https://prove2.me/submissions/f046d3b2-aad5-4310-ab8e-e197a55c1064

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_1e.hex_5a.Thm_GroundTheory_Arith_Abelian_notMem_E0Set_iff
import Theorems.hex_02.hex_07.Thm_GroundTheory_Arith_Abelian_singular_of_dvd_origin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄) {x y : 𝒪}
    (h : (curveK K W).Nonsingular (ι x) (ι y)) (hx : π ∣ x) (hy : π ∣ y) :
    Point.some _ _ h ∉ E0Set K W := by
  rw [notMem_E0Set_iff]
  exact ⟨x, y, h, rfl, singular_of_dvd_origin W hπ h3 h4 hx hy⟩
end GroundTheory.Arith.Abelian
