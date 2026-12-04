-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBE.ckOn_top_of_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:52:59.507823+00:00
-- url     : https://prove2.me/submissions/8b503ea5-bb07-4cca-b9af-19a8bc8188c9

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_cb.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SmoothLevOfCk
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Theorems.hex_84.hex_df.Thm_Formalism_FourierDecayAlt_P5_Rad_cd_ret
import Theorems.hex_07.hex_91.Thm_Formalism_FourierDecayAlt_P5_Rad_isOpen_retDom
import Theorems.hex_98.hex_f7.Thm_Formalism_FourierDecayAlt_P5_Rad_ret_mem
import Theorems.hex_8d.hex_bc.Thm_Formalism_FourierDecayAlt_P5_Rad_ret_self
import Theorems.hex_7a.hex_77.Thm_Formalism_FourierDecayAlt_P5_Rad_self_mem_retDom
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBE
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.PBE
theorem _root_.solution {f : B.Mat k r → E} (hf : ∀ m : ℕ, B.CkOn (m : ℕ∞) (B.GV k r) f) :
    B.CkOn ⊤ (B.GV k r) f := by
  intro g₀ hG
  refine ⟨P5.Rad.retDom g₀, fun Y => f (P5.Rad.ret g₀ Y), P5.Rad.isOpen_retDom g₀, P5.Rad.self_mem_retDom hG,
    ?_, ?_⟩
  · intro Y hY
    apply ContDiffAt.contDiffWithinAt
    rw [show (((⊤ : ℕ∞) : WithTop ℕ∞)) = ∞ from rfl, contDiffAt_infty]
    intro n
    obtain ⟨U, F, hU, hYU, hF, hfF⟩ := hf n (P5.Rad.ret g₀ Y) (P5.Rad.ret_mem hG hY)
    have hr : ContDiffAt ℝ ∞ (P5.Rad.ret g₀) Y :=
      (P5.Rad.cd_ret g₀).contDiffAt ((P5.Rad.isOpen_retDom g₀).mem_nhds hY)
    have hFa : ContDiffAt ℝ n F (P5.Rad.ret g₀ Y) := by
      have := hF.contDiffAt (hU.mem_nhds hYU)
      exact_mod_cast this
    have hcomp : ContDiffAt ℝ n (fun Y' => F (P5.Rad.ret g₀ Y')) Y := hFa.comp Y (hr.of_le (mod_cast le_top))
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(P5.Rad.isOpen_retDom g₀).mem_nhds hY, hr.continuousAt.preimage_mem_nhds (hU.mem_nhds hYU)]
      with Y' h1 h2
    exact hfF _ h2 (P5.Rad.ret_mem hG h1)
  · intro Y hY hYG
    show f Y = f (P5.Rad.ret g₀ Y)
    rw [P5.Rad.ret_self hG hYG hY.1]
end Formalism.FourierDecayAlt.P.PBE
