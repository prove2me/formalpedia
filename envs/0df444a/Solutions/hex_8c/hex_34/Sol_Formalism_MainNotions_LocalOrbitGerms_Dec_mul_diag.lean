-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Dec.mul_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:16:00.090179+00:00
-- url     : https://prove2.me/submissions/7dee4a12-c512-4af0-8073-70903fb98a12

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
import Theorems.hex_42.hex_4c.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_self
import Theorems.hex_21.hex_e8.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_term_zero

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
open Formalism.MainNotions.LocalOrbitGerms.Dec
variable {K : Type} [CommRing K] {n : ℕ}
variable {P Q₁ Q₂ : Fin n × Fin n → Prop} [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
namespace Formalism.MainNotions.LocalOrbitGerms.Dec
theorem _root_.solution (hP : Tri P) (h₁ : ∀ p, Q₁ p → P p) (h₂ : ∀ p, Q₂ p → P p)
    (x : {p // Q₁ p} → K) (y : {p // Q₂ p} → K) (a : Fin n) :
    (mk Q₁ x * mk Q₂ y) a a = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · rw [mk_self, mk_self, one_mul]
  · intro c _ hc
    apply term_zero h₁ h₂
    rintro ⟨h1 | h1, h2 | h2⟩
    · exact hc h1.symm
    · exact hc h1.symm
    · exact hc h2
    · exact hP.irr a (hP.trans a c a h1 h2)
  · intro h
    exact absurd (Finset.mem_univ a) h
end Formalism.MainNotions.LocalOrbitGerms.Dec
