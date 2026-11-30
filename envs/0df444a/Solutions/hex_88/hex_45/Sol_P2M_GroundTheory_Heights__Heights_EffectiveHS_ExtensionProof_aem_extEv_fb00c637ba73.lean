-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_extEv_fb00c637ba73
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:17:08.005133+00:00
-- url     : https://prove2.me/submissions/4be774ac-0948-4bce-8afc-eb3c081da56f

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Theorems.hex_22.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_of_continuousOn_8e622981f183
import Theorems.hex_a4.hex_72.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_contOn_e_1d64a2b4cf8d
import Theorems.hex_81.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_s_apply_0a14c710fa14
import Theorems.hex_f7.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_fsWeight_10b447693fc3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
variable {X : EmbDatum D}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution (Z : ZeroDatum X) (k : Fin X.A.n) :
    AEMeasurable (fun y => extEv Z k ((X.A.chart k).symm y)) (volume.restrict (piece X.A k)) := by
  unfold extEv
  simp_rw [s_apply]
  refine ((Finset.aemeasurable_fun_sum Finset.univ fun i _ => ?_).mul
    (aem_fsWeight X.A k X.e fun i => contOn_e X i k).neg.exp).div_const _
  exact (Finset.aemeasurable_fun_sum Finset.univ fun l _ =>
    (aem_of_continuousOn X.A k (contOn_e X l k)).const_mul _).norm.pow_const 2
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
