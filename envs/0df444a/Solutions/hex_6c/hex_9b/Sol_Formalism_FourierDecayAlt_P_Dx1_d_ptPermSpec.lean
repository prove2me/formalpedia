-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.d_ptPermSpec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:37.690124+00:00
-- url     : https://prove2.me/submissions/8b8ad26b-eb86-4be6-9528-eb1fe2a65629

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_68.hex_65.Thm_Formalism_FourierDecayAlt_P_Dx1_ptPerm_val
import Theorems.hex_92.hex_a8.Thm_Formalism_FourierDecayAlt_P_Dx1_ptPerm_invol
import Theorems.hex_30.hex_ed.Thm_Formalism_FourierDecayAlt_P_Dx1_ptMat_monoP
import Theorems.hex_da.hex_7e.Thm_Formalism_FourierDecayAlt_P_Dx1_monomialMatrix_eq_hMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution : PtPermSpec := by
  intro p i _
  exact ⟨ptPerm_val p, ptMat_monoP p, by rw [ptMat_monoP, monomialMatrix_eq_hMat _ _ (ptPerm_invol p)]⟩
end Formalism.FourierDecayAlt.P.Dx1
