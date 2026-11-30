-- Prove2me | solution 1 for Formalism.L2.Pj.curveInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:50:57.88337+00:00
-- url     : https://prove2.me/submissions/b206a778-39c7-4731-ac98-3944d79ee67d

import Definitions.hex_cb.hex_7a.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveOpen
import Definitions.hex_f9.hex_b0.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveInj
import Theorems.hex_ae.hex_5c.Thm_Formalism_L2_Pj_CurveInj_fraction_zero_injective
import Theorems.hex_f1.hex_69.Thm_Formalism_L2_Pj_formsEvR_single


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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c)
  (hT : GenFromTest (T.Q.Xo j) T.Q.c hG)
namespace Formalism.L2.Pj
theorem _root_.solution [Finite (Comp (T.Q.Xo j) T.Q.c)] (hV : GenValInjSt h j hG) {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (la : HeightOneSpectrum (𝓞 (recB h.toLawsCore).KO))
    (f : ↥(Frac0 (recPlus h j hj) la G.w))
    (hf : ∀ Z : Comp (T.Q.Xo j) T.Q.c,
      phiZ (recPlus h j hj) la G.N (Om Z) (formsEvR j hG hT Z) G.w f = 0) : f = 0 :=
  CurveInj.fraction_zero_injective (recPlus h j hj) la G.N (fun Z : Comp (T.Q.Xo j) T.Q.c => Om Z)
    (fun Z => formsEvR j hG hT Z) G.w
    (fun u F hF => hV u F fun Z => (formsEvR_single j hG hT Z _ _).symm.trans (hF Z)) f hf
end Formalism.L2.Pj
