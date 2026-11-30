-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Germ.mk_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:09:42.904774+00:00
-- url     : https://prove2.me/submissions/6d99284f-977a-4be2-abfc-827702f07459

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
import Theorems.hex_50.hex_b4.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_mk_diag
import Theorems.hex_79.hex_c1.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_mk_pos
import Theorems.hex_c2.hex_a1.Thm_Formalism_MainNotions_LocalOrbitGerms_Germ_mk_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open scoped Topology
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Germ
variable {K : Type} [CommRing K] {n : ℕ}
namespace Formalism.MainNotions.LocalOrbitGerms.Germ
theorem _root_.solution (P : Fin n × Fin n → Prop) [DecidablePred P] (A : Matrix (Fin n) (Fin n) K)
    (h1 : ∀ a, A a a = 1) (h0 : ∀ a b, a ≠ b → ¬ P (a, b) → A a b = 0) :
    mk P (fun p : {p // P p} => A p.1.1 p.1.2) = A := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rw [mk_diag, h1]
  · by_cases h : P (a, b)
    · rw [mk_pos P _ hab h]
    · rw [mk_neg P _ hab h, h0 a b hab h]
end Formalism.MainNotions.LocalOrbitGerms.Germ
