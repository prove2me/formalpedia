-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Grp.isInt_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:59.125518+00:00
-- url     : https://prove2.me/submissions/e512c6fc-f711-40f2-823a-ebdf4589f354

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
theorem _root_.solution {P : Fin n × Fin n → Prop} [DecidablePred P] (hne : ∀ p, P p → p.1 ≠ p.2)
    (R : Subring K) (x : {p // P p} → K) : IsInt R (mk P x) ↔ ∀ p, x p ∈ R := by
  constructor
  · rintro h ⟨⟨a, b⟩, hp⟩
    have := h a b
    rwa [mk_pos P x (hne _ hp) hp] at this
  · intro h a b
    by_cases hab : a = b
    · subst hab
      rw [mk_diag]
      exact R.one_mem
    · by_cases hp : P (a, b)
      · rw [mk_pos P x hab hp]
        exact h _
      · rw [mk_neg P x hab hp]
        exact R.zero_mem
end Formalism.MainNotions.LocalOrbitGerms.Grp
