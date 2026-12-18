-- Prove2me | solution 1 for GlobalTheory.QLogStep.ql_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T04:08:25.073627+00:00
-- url     : https://prove2.me/submissions/cce26418-f935-4f2d-b091-f03bd6040ab0

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithmStatement
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_3d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDecompositionOfTangentDivisibleByPStatement
import Definitions.hex_c5.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfLinearZeroCoboundaryZeroFractionsStatement
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmDivisionStepDecomposition
import Theorems.hex_34.hex_81.Thm_GlobalTheory_QLogStep_ql_add
import Theorems.hex_e3.hex_34.Thm_GlobalTheory_QLogStep_ql_smul
import Theorems.hex_20.hex_e8.Thm_GlobalTheory_QLogStep_ql_zero
import Theorems.hex_88.hex_1e.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_comb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_c1.hex_ed.Thm_GlobalTheory_FlagTan_IsWedgeVal_comb
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_FormalLog_CZ_cons
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_76.hex_12.Thm_GlobalTheory_ProjVar_CxExt_induction
import Theorems.hex_72.hex_b1.Thm_GlobalTheory_RigidGeneric_Agr_comb
import Theorems.hex_72.hex_70.Thm_GlobalTheory_RigidGeneric_Pulls_comb
import Theorems.hex_84.hex_28.Thm_GlobalTheory_SS_Smoothening_Cov_empty
import Theorems.hex_4e.hex_c0.Thm_P2M_GlobalTheory_ShFam_Descent_Comparison__comb_d2b71234ad24
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QLogStep
variable {O E : Type} [CommRing O] [CommRing E] [Algebra O E] {d : ℕ}
namespace GlobalTheory.QLogStep
theorem _root_.solution {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O} (hμ : ∀ i, constantCoeff (μ i) = 0)
    {ι : Type} [Fintype ι] (b : ι → O) (e : ι → MvPowerSeries (Fin d) E)
    (he : ∀ i, QL μ ⊤ (e i)) : QL μ ⊤ (comb b e) := by
  unfold comb
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact ql_zero hμ _
  | cons i s hi ih => rw [Finset.sum_cons]; exact ql_add hμ (ql_smul hμ _ (he i)) ih
end GlobalTheory.QLogStep
