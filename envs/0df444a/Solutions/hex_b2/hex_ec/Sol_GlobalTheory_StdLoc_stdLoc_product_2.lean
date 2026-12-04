-- Prove2me | solution 2 for GlobalTheory.StdLoc.stdLoc_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:31:24.758063+00:00
-- url     : https://prove2.me/submissions/438222ac-a072-4e2d-8570-6b6e1b9f5a84

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_50.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionMaxLevelUnitaryModIdealStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLevelUnitaryCongrModIdealStatement
import Definitions.hex_39.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGLRingOfIntegersQuotientProdFactorsStatement
import Definitions.hex_3a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBlockParabolicSubgroupGLStatement
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBlockLevel
import Theorems.hex_71.hex_20.Thm_GlobalTheory_StdLoc_glVol_add
import Theorems.hex_56.hex_22.Thm_GlobalTheory_StdLoc_glVol_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
noncomputable section
open GlobalTheory GlobalTheory.StdLoc
namespace GlobalTheory.StdLoc
theorem _root_.solution {q : ℝ} (hq : 1 < q) (c a a' : ℕ) :
    (∏ i ∈ Finset.Icc 1 a, (1 - (q ^ (a' + i))⁻¹))⁻¹ * blockIdx q c a a' * ((q ^ (c * a * a'))⁻¹ * glVol q a) = 1 := by
  have h1 := glVol_pos hq a
  have h2 := glVol_pos hq a'
  have h3 : (0 : ℝ) < q ^ (c * a * a') := pow_pos (by linarith) _
  have h4 : 0 < ∏ i ∈ Finset.Icc 1 a, (1 - (q ^ (a' + i))⁻¹) := by
    have := glVol_add q a' a
    have h5 := glVol_pos hq (a' + a)
    rw [this] at h5
    exact pos_of_mul_pos_right h5 h2.le
  rw [blockIdx, add_comm a a', glVol_add]
  generalize ∏ i ∈ Finset.Icc 1 a, (1 - (q ^ (a' + i))⁻¹) = P at h4 ⊢
  field_simp
end GlobalTheory.StdLoc
