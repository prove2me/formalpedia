-- Prove2me | solution 1 for Formalism.L2.DIV.LiftTest.toyB_dZ_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:49:55.117939+00:00
-- url     : https://prove2.me/submissions/f84f1520-2f09-483e-b7b8-e43e332f1f11

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_6c.hex_56.Thm_Formalism_L2_DIV_LiftTest_toyB_blockHyp
import Theorems.hex_fe.hex_ee.Thm_Formalism_L2_DIV_LiftTest_toyB_dZ_pos
import Theorems.hex_76.hex_7e.Thm_Formalism_L2_DIV_BlockDat_tt_dZ_le_one
import Theorems.hex_b6.hex_89.Thm_Formalism_L2_DIV_LiftTest_reg_hphi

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
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]
namespace Formalism.L2.DIV.LiftTest
theorem _root_.solution (v0 : InfinitePlace ℚ) : (exampleB G).dZ (trivialCharacterLevel G ⊥) (exampleB G).ZH = 1 := by
  have h1 : (exampleB G).dZ (trivialCharacterLevel G ⊥) (exampleB G).ZH ≤ 1 :=
    BlockDat.tt_dZ_le_one (toyB_blockHyp G ⊥ v0) (regPhi G) (reg_hphi G)
  have h2 := toyB_dZ_pos G ⊥
  omega
end Formalism.L2.DIV.LiftTest
