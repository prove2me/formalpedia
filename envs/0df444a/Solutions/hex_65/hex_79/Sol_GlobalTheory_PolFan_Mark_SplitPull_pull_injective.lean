-- Prove2me | solution 1 for GlobalTheory.PolFan.Mark.SplitPull.pull_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:11:48.447515+00:00
-- url     : https://prove2.me/submissions/4b3837dd-5cf1-4a00-8cc4-56f45891fa87

import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsMarkedBalancedIntFormPullbackIffSplitSurjectio
import Theorems.hex_c4.hex_fb.Thm_GlobalTheory_PolFan_Mark_SplitPull_pull_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_c7.hex_74.Thm_GlobalTheory_KS_EpsDer_pull_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_ed.hex_0f.Thm_GlobalTheory_SecAff_pull_pull
import Theorems.hex_01.hex_bb.Thm_GlobalTheory_SecLimit_pull_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_94.hex_70.Thm_GlobalTheory_SheafPull_pull_pull
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_da.hex_8e.Thm_GlobalTheory_TorusDefect_pull_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.Mark GlobalTheory.PolFan.Mark.SplitPull
variable {O : Type} [CommRing O] {bar : O → O} {ψ lab : InvFun O}
  {X X₁ : Type} [AddCommGroup X] [Module O X] [AddCommGroup X₁] [Module O X₁]
  {r : X →ₗ[O] X₁} {s : X₁ →ₗ[O] X}
namespace GlobalTheory.PolFan.Mark.SplitPull
theorem _root_.solution (h : ∀ a, r (s a) = a) : Function.Injective (pull r) :=
  Function.LeftInverse.injective (pull_pull h)
end GlobalTheory.PolFan.Mark.SplitPull
