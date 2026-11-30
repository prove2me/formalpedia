-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Grp.isLowUni_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:09:02.134147+00:00
-- url     : https://prove2.me/submissions/3a7092bc-5e9c-41e5-a5c8-1ac336e4b1a1

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_21.hex_52.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_mk_diag
import Theorems.hex_61.hex_75.Thm_Formalism_MainNotions_LocalOrbitGerms_Grp_mk_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Grp
variable {K : Type} [CommRing K] {n : ℕ}
namespace Formalism.MainNotions.LocalOrbitGerms.Grp
theorem _root_.solution {P : Fin n × Fin n → Prop} [DecidablePred P] (hP : ∀ p, P p → p.2 < p.1)
    (x : {p // P p} → K) : IsLowUni (mk P x) := by
  refine ⟨fun i j hij => ?_, mk_diag P x⟩
  have hij' : i < j := hij
  exact mk_neg P x hij'.ne (fun hp => lt_asymm hij' (hP (i, j) hp))
end Formalism.MainNotions.LocalOrbitGerms.Grp
