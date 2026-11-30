-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_dens_b8c02a1a1004
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:45.390687+00:00
-- url     : https://prove2.me/submissions/e3c5d7cd-f2cf-4347-a2db-7f34b523aead

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Theorems.hex_22.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_of_continuousOn_8e622981f183
import Theorems.hex_0a.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_wt_fe061d41de2f
import Theorems.hex_88.hex_45.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_extEv_fb00c637ba73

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
theorem _root_.solution (Z : ZeroDatum X) (m : ℕ) (k : Fin X.A.n) (u : X.U → ℂ)
    (hu : ContinuousOn (u ∘ (X.A.chart k).symm) (X.A.chart k).target) (w : ℝ → ℝ)
    (hw : Measurable w) :
    AEMeasurable (fun y => ENNReal.ofReal (2 ^ D * ‖u ((X.A.chart k).symm y)‖ ^ 2 *
      Real.exp (-X.wt m k ((X.A.chart k).symm y)) * w (extEv Z k ((X.A.chart k).symm y))))
      (volume.restrict (piece X.A k)) :=
  (((((aem_of_continuousOn X.A k hu).norm.pow_const 2).const_mul _).mul
    (aem_wt X m k).neg.exp).mul (hw.comp_aemeasurable (aem_extEv Z k))).ennreal_ofReal
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
