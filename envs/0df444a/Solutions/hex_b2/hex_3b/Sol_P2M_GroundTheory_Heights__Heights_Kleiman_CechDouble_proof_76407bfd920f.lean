-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_proof_76407bfd920f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:16:08.258312+00:00
-- url     : https://prove2.me/submissions/0410de4a-fe28-45bc-96c8-b9eb57b7a32a

import Mathlib
import Definitions.hex_47.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_CechDoubleSt
import Definitions.hex_5f.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDSq
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDoubleStair
import Definitions.hex_3c.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PCechDouble
import Theorems.hex_e1.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_hdeg_equiv_bba7c94c79f8
import Theorems.hex_b5.hex_18.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_dbl_good_11420f17daf7
import Theorems.hex_b0.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CechDouble_Stair_DblData_equiv_a3e28b94663a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
noncomputable section
universe u v w
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace CechDouble
theorem _root_.solution : CechDouble.Statement := by
  intro S _ Ω _ N r x y E _ _ A B M hM₁ hM₂ hA hB n
  obtain ⟨e₁⟩ := CechDouble.hdeg_equiv A (CechDouble.aug_mono M A _ hM₁ hA) n
  obtain ⟨e₂⟩ := CechDouble.hdeg_equiv B
    (CechDouble.aug_mono (fun J I => M I J) B _ (fun J J' I hJ => hM₂ I J J' hJ) hB) n
  obtain ⟨e₃⟩ := CechDouble.Stair.DblData.equiv _ (CechDouble.dbl_good A B hM₁ hM₂ hA hB) n
  exact ⟨(e₁.trans e₃).trans e₂.symm⟩
end CechDouble
end GroundTheory.Heights₂.Heights.Kleiman
