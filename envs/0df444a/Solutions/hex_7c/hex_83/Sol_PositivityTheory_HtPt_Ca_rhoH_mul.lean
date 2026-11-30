-- Prove2me | solution 1 for PositivityTheory.HtPt.Ca.rhoH_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:31:44.965162+00:00
-- url     : https://prove2.me/submissions/fdb940aa-159a-40b8-864c-8967498b9f83

import Definitions.hex_10.hex_27.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1IdentityLeft
import Definitions.hex_af.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CanonA
import Definitions.hex_e9.hex_d0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_BilinearPartAx3
import Theorems.hex_fd.hex_e6.Thm_PositivityTheory_HtPt_Ca_bil_ad_mul
import Theorems.hex_79.hex_47.Thm_PositivityTheory_HtPt_Ca_rho_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ca
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
variable {R : Type} [CommRing R] {d : ℕ}
variable {O : Type} [CommRing O] [StarRing O]
namespace PositivityTheory.HtPt.Ca
theorem _root_.solution (B : FB R d O) (a b : O) : rhoH B (a * b) = rhoH B a * rhoH B b := by
  apply LinearMap.ext
  rintro ⟨u, v⟩
  refine Prod.ext ?_ ?_
  · simp [rhoH, rho_mul, Matrix.mulVec_mulVec]
  · simp [rhoH, rho_mul, star_mul, bil_ad_mul, Matrix.transpose_mul, Matrix.add_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.transpose_add]
    abel
end PositivityTheory.HtPt.Ca
