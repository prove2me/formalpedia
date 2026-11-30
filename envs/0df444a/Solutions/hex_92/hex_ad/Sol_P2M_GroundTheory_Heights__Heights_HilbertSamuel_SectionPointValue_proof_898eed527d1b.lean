-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_proof_898eed527d1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:34.090816+00:00
-- url     : https://prove2.me/submissions/c74842a6-5c97-410a-914c-1aba12c49ba6

import Mathlib
import Definitions.hex_25.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionPointValue
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_2c.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionPointValue
import Theorems.hex_65.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_continuousOn_f3a6b1f1a0b8
import Theorems.hex_f5.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_secNormAt_eq_08a499518130
import Theorems.hex_99.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_val_mul_243d79405564
import Theorems.hex_1b.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionPointValue_common_denom_4d4d82640fa6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open SectionPointValue
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SectionPointValue
theorem _root_.solution : SectionPointValue.Statement := by
  intro K _ ι _ Ω _ y A hrel hA
  refine ⟨fun n => w y A n, fun n s => val_continuousOn hA s.2, ?_, ?_, ?_, ?_⟩
  · intro n s dg dh g h z hg hh hd hy hz
    exact val_spec s.2 hz ⟨dg, dh, hg, hh, hd, hy⟩
  · intro n s z hz
    exact secNormAt_eq s.2 hz
  · intro n k s t st he z hz
    exact val_mul s.2 t.2 st.2 he hz
  · intro n r s
    exact common_denom hrel (fun i => s i) fun i => (s i).2
end SectionPointValue
end GroundTheory.Heights₂.Heights.HilbertSamuel
