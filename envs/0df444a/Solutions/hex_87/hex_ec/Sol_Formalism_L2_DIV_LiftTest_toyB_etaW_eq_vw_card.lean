-- Prove2me | solution 1 for Formalism.L2.DIV.LiftTest.toyB_etaW_eq_vw_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:54:31.224834+00:00
-- url     : https://prove2.me/submissions/9854617f-c55d-481e-a39d-69dc926f9609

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
import Theorems.hex_06.hex_84.Thm_Formalism_L2_DIV_LiftTest_example_invariant_subspace_top
import Theorems.hex_39.hex_bd.Thm_Formalism_L2_DIV_BlockDat_tt_eta
import Theorems.hex_16.hex_45.Thm_Formalism_L2_DIV_LiftTest_reg_ha
import Theorems.hex_3d.hex_06.Thm_Formalism_L2_DIV_LiftTest_reg_hb
import Theorems.hex_46.hex_0c.Thm_Formalism_L2_DIV_LiftTest_toyB_dZ_eq_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.LiftTest
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.DIV.Test
variable (G : Type) [Group G] [Fintype G]
namespace Formalism.L2.DIV.LiftTest
theorem _root_.solution (w : HeightOneSpectrum (𝓞 ℚ)) :
    ((exampleB G).etaW (trivialCharacterLevel G ⊥) (exampleB G).ZH w : ℤ) = vw w ((Fintype.card G : ℕ) : ℚ) := by
  obtain ⟨v0⟩ : Nonempty (InfinitePlace ℚ) := inferInstance
  have h := BlockDat.tt_eta (toyB_blockHyp G ⊥ v0) (example_invariant_subspace_top G ⊥) (Fintype.card G) Fintype.card_pos
    (reg_ha G) (reg_hb G) w
  rw [toyB_dZ_eq_one G v0] at h
  simpa using h
end Formalism.L2.DIV.LiftTest
