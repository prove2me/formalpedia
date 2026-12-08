-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.realStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:40:58.665985+00:00
-- url     : https://prove2.me/submissions/99f26977-77a9-469f-a0ca-b838d94d018b

import Definitions.hex_5a.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_PairFormula
import Definitions.hex_44.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ScaleZeroIff
import Theorems.hex_f3.hex_38.Thm_Formalism_MainNotions_TestSideCounting_realAt_gen
import Theorems.hex_02.hex_05.Thm_Formalism_GM_DimensionMonotonicity_pol_iff
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_d9.hex_db.Thm_Formalism_L2_G_Model_dual_edge
import Theorems.hex_77.hex_35.Thm_Formalism_L2_G_Model_dual_edgeBasis
import Theorems.hex_68.hex_22.Thm_Formalism_L2_G_Model_edgeBasis
import Theorems.hex_28.hex_7e.Thm_Formalism_L2_G_Model_inWj_iff
import Theorems.hex_75.hex_40.Thm_Formalism_L2_G_Model_invT_mul_D
import Theorems.hex_ca.hex_36.Thm_Formalism_L2_G_Model_kapR_alg
import Theorems.hex_22.hex_4f.Thm_Formalism_L2_G_Model_latDual_colSpan
import Theorems.hex_9b.hex_a4.Thm_Formalism_L2_G_Model_pQ_ne
import Theorems.hex_30.hex_ea.Thm_Formalism_L2_G_Model_p_eq
import Theorems.hex_75.hex_a1.Thm_Formalism_L2_G_Model_pol_iff
import Theorems.hex_ec.hex_61.Thm_Formalism_L2_G_Model_pol_of_map
import Theorems.hex_df.hex_d5.Thm_Formalism_L2_G_Model_w_ne
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det
import Theorems.hex_6f.hex_cc.Thm_Formalism_MainNotions_Pf14_w_ne
import Theorems.hex_0f.hex_40.Thm_Formalism_MainNotions_TestSideCounting_multDiv_kapFl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.Pf14 Formalism.MainNotions.SourceCleaning
open Formalism.MainNotions.G.LatticeSystems (la_tw lb_D la_tw_det lb_D_det)
open Formalism.L2.G.Model (Lin Th0 Aa Lin_Pol dE invT_mul_D dual_edgeBasis dual_edge edgeBasis latDual_colSpan w_ne p_eq pQ_ne
  kapR kapR_alg pol_iff inWj_iff pol_of_map)
open Formalism.L2.G.Model.TS
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (C CLa : ℝ) : RealStep C CLa := by
  intro p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar hSet H φ hφ K
    _ _ hk hrk F hFr E' hE' nb B hB hli hc e he htgt hm g hhm hg hbasis FsB hFsB Θ hΘ
  have hkr : orbitWindowCount r de h x + 2 * r ≤ (m + 1) - r := H.2.2.2.2.2.2.2.1
  have hr2 : 2 ≤ r := H.2.1
  exact realAt_gen hSet.1 φ hφ (by omega) r (by omega) (by omega) (dT TT lam0) _ _
    (multDiv_kapFl O p (dvrOfStd hSet).p_mem (dT TT lam0)) e he htgt hm g hhm hg hbasis Θ hΘ
end Formalism.MainNotions.TestSideCounting
