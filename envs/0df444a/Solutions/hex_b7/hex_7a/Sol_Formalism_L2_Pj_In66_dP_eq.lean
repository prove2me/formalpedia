-- Prove2me | solution 1 for Formalism.L2.Pj.In66.dP_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:42:42.934257+00:00
-- url     : https://prove2.me/submissions/6ec1eb24-580e-4650-81cf-a2b19868046f

import Definitions.hex_48.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_ResChPrime
import Definitions.hex_89.hex_0a.Def_Formalism_LocalToGlobal_ProjectiveLattices_PhiSetPullSub
import Theorems.hex_04.hex_fc.Thm_Formalism_L2_Pj_LocView_latticeRank_eq_finrank_of_linearEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.BasicNotions Formalism.MainNotions NumberField
open Formalism.L2.Pj.In66
variable {D : D7} {Q : Par D} (G : In66 Q)
namespace Formalism.L2.Pj.In66
theorem _root_.solution (hL : G.PinLat) {j : ℕ} (hj : 1 ≤ j) (hm : j < D.R.m) {la : IsDedekindDomain.HeightOneSpectrum (𝓞 Q.c.F)}
    {z : PointsOfFlagModel.Pt (G.Tw j (WeightAlgebra.resCh la)) .yy} (hz : G.IsAlgPt j la z) {η} (hr : G.rel j (WeightAlgebra.resCh la) η z)
    (A : DatAt ((G.Tw j (WeightAlgebra.resCh la)).Y z.1) z.2.2.1) :
    (G.P.loc (G.dat j) (WeightAlgebra.resCh la)).dP η = Module.finrank ℤ A.Ylat := by
  have h := hL j hj hm la z hz η hr A
  exact h.elim fun e _ => LocView.latticeRank_eq_finrank_of_linearEquiv _ η e
end Formalism.L2.Pj.In66
