-- Prove2me | solution 1 for GlobalTheory.Mum.EndModel.extLam_lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:52:54.731473+00:00
-- url     : https://prove2.me/submissions/fcd8eb70-644f-4ffc-92b4-2247578fa367

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_NeTopOfAdmissibleBase
import Definitions.hex_e6.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ConclusionNotEmpty
import Definitions.hex_56.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSquareUnique
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfSubsingleton
import Definitions.hex_0f.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinEndOfOLinear
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_76.hex_0f.Thm_GlobalTheory_LamPull_lbIso_lam_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_dd.hex_81.Thm_GlobalTheory_SharpAdjoint_isLB_linComb
import Theorems.hex_be.hex_90.Thm_GlobalTheory_SiegelOfPolarised_lbIso_lam_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_87.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_idIso_isGen
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.EndModel
open ReciprocityTheory.ChartRestriction.G.Out.InhTate
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I} {A : PolAV (Sp (FractionRing R))}
  {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G]
namespace GlobalTheory.Mum.EndModel
theorem _root_.solution (L : LB G.left) (hL : L.IsLB) :
    ExtLam G (L.pull (pullback.fst G.hom (jK R))) (abelian₂ G L) := by
  refine ⟨LB.isLB_linComb hL _ _, fun κ₂ hκ => ?_⟩
  exact GlobalTheory.LamPull.lbIso_lam_pull (isGrpPullback_pullback G (jK R)) hL (pull_isLB hL _)
    ⟨idIso _, idIso_isGen (pull_isLB hL _)⟩ hκ
end GlobalTheory.Mum.EndModel
