-- Prove2me | solution 1 for PI.PoleLengthCount.steps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:16:42.588267+00:00
-- url     : https://prove2.me/submissions/ba9a190e-e02e-4a6d-bb06-f09b43a3cbe2

import Definitions.hex_43.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_AALeAAp
import Definitions.hex_74.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Assemble
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Definitions.hex_8c.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiBallFrom
import Definitions.hex_0b.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Closed
import Definitions.hex_df.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_Taylor
import Definitions.hex_0f.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_PiLenHolds
import Definitions.hex_56.hex_b1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FiltLenF
import Definitions.hex_91.hex_99.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SumAntidiagonalTuple
import Definitions.hex_33.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_StepsOf
import Theorems.hex_ca.hex_31.Thm_PI_PoleLengthCount_ball_product_length
import Theorems.hex_72.hex_d5.Thm_PI_PoleLengthCount_column_derivative
import Theorems.hex_82.hex_01.Thm_PI_PoleLengthCount_hasse_preserves_kernel
import Theorems.hex_32.hex_59.Thm_PI_PoleLengthCount_image_filtration_decreasing
import Theorems.hex_a8.hex_f2.Thm_PI_PoleLengthCount_liftMul_of
import Theorems.hex_86.hex_cc.Thm_PI_PoleLengthCount_piLen_holds
import Theorems.hex_39.hex_82.Thm_PI_PoleLengthCount_pole_length_assemble
import Theorems.hex_e0.hex_5f.Thm_PI_PoleLengthCount_restricted_derivative_linear
import Theorems.hex_ab.hex_7c.Thm_PI_PoleLengthCount_taylor_holds
import Theorems.hex_29.hex_28.Thm_PI_PoleLengthCount_unit_columns_holds
import Theorems.hex_2b.hex_56.Thm_PI_PoleLengthCount_vanishingOnQuadric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PI PI.PoleLengthCount
namespace PI.PoleLengthCount
theorem _root_.solution (hBQ : BallQuot) : Steps := by
  intro D B P j X ka wL wF G la Q S CRm T e c hOk hw hL
  have h3 := unit_columns_holds G la Q S CRm T c hOk hw
  exact ⟨image_filtration_decreasing G la T,
    pole_length_assemble G la Q S CRm T e c hOk hw hL (hasse_preserves_kernel G la) (vanishingOnQuadric G la) h3 (taylor_holds G la)
      (column_derivative G la) (restricted_derivative_linear G la) (liftMul_of Q T hOk.2.1 h3),
    ball_product_length piLen_holds hBQ G la Q S CRm T e c hOk⟩
end PI.PoleLengthCount
