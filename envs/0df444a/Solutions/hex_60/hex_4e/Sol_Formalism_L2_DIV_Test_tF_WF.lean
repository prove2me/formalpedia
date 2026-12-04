-- Prove2me | solution 1 for Formalism.L2.DIV.Test.tF_WF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:43:18.457431+00:00
-- url     : https://prove2.me/submissions/7f8b0190-b409-4443-a0d4-c9a80cd8f8b9

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_ae.hex_85.Thm_Formalism_L2_DIV_DefFam_side_WF
import Theorems.hex_99.hex_be.Thm_Formalism_L2_DIV_DefFam_side_Pos
import Theorems.hex_64.hex_2b.Thm_Formalism_L2_DIV_DefFam_side_Proviso
import Theorems.hex_84.hex_21.Thm_Formalism_L2_DIV_DefFam_side_Types
import Theorems.hex_73.hex_22.Thm_Formalism_L2_DIV_Test_tF_ok
import Theorems.hex_15.hex_8c.Thm_Formalism_L2_DIV_Test_tZs_stable
import Theorems.hex_e9.hex_aa.Thm_Formalism_L2_DIV_Test_tZs_inBlock
import Theorems.hex_f5.hex_95.Thm_Formalism_L2_DIV_Test_tF_rows
import Theorems.hex_0b.hex_65.Thm_Formalism_L2_DIV_Test_tF_same
import Theorems.hex_8e.hex_a5.Thm_Formalism_L2_DIV_Test_tF_sep
import Theorems.hex_1c.hex_24.Thm_Formalism_L2_DIV_Test_tF_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov
namespace Formalism.L2.DIV.Test
theorem _root_.solution (P : Subgroup G3) :
    (tF.side P 1 tZs).WF ∧ (tF.side P 1 tZs).Pos ∧ (tF.side P 1 tZs).Proviso ∧ (tF.side P 1 tZs).Types := by
  exact ⟨tF.side_WF tF_ok P 1 tZs tZs_stable tZs_inBlock tF_sep, tF.side_Pos P 1 tZs (tF_rows P),
    tF.side_Proviso tF_ok P 1 tZs (tF_rat P), tF.side_Types tF_ok P 1 tZs tZs_stable tF_sep (tF_same P)⟩
end Formalism.L2.DIV.Test
