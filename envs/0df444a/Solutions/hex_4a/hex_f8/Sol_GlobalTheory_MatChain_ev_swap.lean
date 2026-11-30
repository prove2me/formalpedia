-- Prove2me | solution 1 for GlobalTheory.MatChain.ev_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:14:34.860055+00:00
-- url     : https://prove2.me/submissions/aaafb0ca-990a-4fc5-a9f0-fcd3cdb1f94a

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermPointsNoConstantTermFirstZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_2d.hex_d7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FoldPermutation
import Definitions.hex_27.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_FormalGroupLawPointMaps
import Definitions.hex_56.hex_12.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantCoeffInvariantOperatorAlongMatrix
import Theorems.hex_a7.hex_fb.Thm_GlobalTheory_DerivEndo_cc_pt
import Theorems.hex_81.hex_bd.Thm_GlobalTheory_DerivEndo_ev_ev
import Theorems.hex_8f.hex_09.Thm_GlobalTheory_DerivEndo_ev_pt
import Theorems.hex_33.hex_4d.Thm_GlobalTheory_DerivEndo_noConst_two
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
import Theorems.hex_ca.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_cc_pt
import Theorems.hex_27.hex_f0.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_ev
import Theorems.hex_30.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_ev_pt
import Theorems.hex_bd.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_jac_F
import Theorems.hex_f3.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_cc_pt
import Theorems.hex_23.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_ev_ev
import Theorems.hex_61.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_ev_pt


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
open GlobalTheory GlobalTheory.MatChain
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB Formalism.L2.Pj GlobalTheory.DerivEndo
open ReciprocityTheory.ChartRestriction.G.TB.LogPf (Jac Ar jac_F)
variable {k : Type} [CommRing k] {d n : ℕ}
variable (G : FGLaw k d) (j : Fin n) (v : Fin d → k)
variable {G j v}
namespace GlobalTheory.MatChain
theorem _root_.solution {a b : Pt k n d} (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (f : PS k 2 d) : ev ![a, b] (ev (n := 2) ![pt k d 1, pt k d 0] f) = ev ![b, a] f := by
  have hab := noConst_two ha hb
  rw [ev_ev hab (noConst_two (cc_pt 1) (cc_pt 0))]
  congr 1
  funext j l
  fin_cases j
  · exact ev_pt hab 1 l
  · exact ev_pt hab 0 l
end GlobalTheory.MatChain
