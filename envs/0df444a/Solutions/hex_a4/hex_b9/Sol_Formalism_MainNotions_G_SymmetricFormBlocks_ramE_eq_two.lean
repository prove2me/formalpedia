-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.ramE_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:35:06.992137+00:00
-- url     : https://prove2.me/submissions/b1a46234-9fd0-4859-a347-e9b1883e33e7

import Definitions.hex_8e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemIntPolIff
import Definitions.hex_3a.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundOfDualFamilies
import Theorems.hex_f1.hex_c5.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_pow
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_92.hex_f5.Thm_Formalism_MainNotions_G_dvrOfStd_sq
import Theorems.hex_85.hex_ef.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_nv_irr__2c681f45997d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution : ramE X.p X.O = 2 := by
  have h2 : X.setting.w ^ 2 = (X.p : X.O) := Formalism.MainNotions.G.dvrOfStd_sq X.std
  have : ramE X.p X.O = dvrOrderNat (X.p : X.O) := rfl
  rw [this, ← h2, dvr_order_pow X.setting.w_irr.ne_zero, nv_irr' X.setting.w_irr]
end Formalism.MainNotions.G.SymmetricFormBlocks
