-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.colSlopeEq_of_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:37:59.024284+00:00
-- url     : https://prove2.me/submissions/813b994b-b6d0-4924-a830-a2752bf70b71

import Mathlib
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Definitions.hex_ff.hex_ac.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_KronDetScalar
import Definitions.hex_9d.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_Inhabit
import Definitions.hex_9f.hex_71.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardSlopeBound_GramMatrixDuality
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_87.hex_03.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PZBasis
import Theorems.hex_64.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_standard_basis_z
import Theorems.hex_7c.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colSlopeEq_of
import Theorems.hex_54.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_translate_span_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module MvPolynomial
open scoped Matrix TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree Formalism.GradedWeylDivisibility
open Formalism.REAL (fockF)
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) (h3 : QSlope D) : ColSlopeEq D := colSlopeEq_of translate_span_eq standard_basis_z D h3
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
