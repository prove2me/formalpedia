-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.evaluationNeZero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:34.761061+00:00
-- url     : https://prove2.me/submissions/f0035b38-bc52-486a-a62b-de7e1bc67114

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
import Theorems.hex_48.hex_ac.Thm_Formalism_L2_GenusGluing_Gen_one_tmul_injective
import Theorems.hex_2e.hex_68.Thm_Formalism_L2_GenusGluing_Gen_eAt_eq
import Theorems.hex_cc.hex_b6.Thm_Formalism_L2_DIV_idemAd_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution : EAtNeZero := by
  intro F E _ _ _ _ _ v h
  rw [eAt_eq, ← TensorProduct.tmul_zero (R := F) (Formalism.L2.Herm.Af F) (1 : E)] at h
  have h2 := one_tmul_injective h
  have h3 : ((Formalism.L2.DIV.idemAd (fun w => w = v) : Formalism.UG.intAd F) : Formalism.L2.Herm.Af F) v =
      (0 : Formalism.L2.Herm.Af F) v := by rw [h2]
  rw [Formalism.L2.DIV.idemAd_pos (P := fun w => w = v) rfl] at h3
  exact one_ne_zero h3
end Formalism.L2.GenusGluing.Gen
