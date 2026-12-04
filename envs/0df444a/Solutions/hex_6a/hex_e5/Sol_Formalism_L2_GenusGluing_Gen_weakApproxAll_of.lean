-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.weakApproxAll_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:19:52.816373+00:00
-- url     : https://prove2.me/submissions/e1be2410-edde-428d-bdec-f421329bda34

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_e5.hex_e6.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_WeakApproxAllOf
import Theorems.hex_c8.hex_9a.Thm_Formalism_L2_GenusGluing_Gen_weakApproxU_at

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
theorem _root_.solution : ShiftDiag → CayleyStep → IntAtInv → WeakApproxAll := by
  intro hSD hCS hII F E _ _ _ _ _ _ hc n x hx v
  exact weakApproxU_at hSD hCS hII hc n x hx v
end Formalism.L2.GenusGluing.Gen
