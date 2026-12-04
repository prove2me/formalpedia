-- Prove2me | solution 1 for GlobalTheory.StdLoc.stdLoc_product
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-04T15:22:16.633865+00:00
-- url     : https://prove2.me/submissions/3864969f-15ca-41ea-8a40-dbc199864dd4

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_00.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowBlockIndicatorFromLtIff
import Definitions.hex_50.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReductionMaxLevelUnitaryModIdealStatement
import Definitions.hex_27.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLevelUnitaryCongrModIdealStatement
import Definitions.hex_39.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardGLRingOfIntegersQuotientProdFactorsStatement
import Definitions.hex_3a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardBlockParabolicSubgroupGLStatement
import Definitions.hex_54.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexBlockLevel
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
theorem solution {q : ℝ} (hq : 1 < q) (c a a' : ℕ) :
    (∏ i ∈ Finset.Icc 1 a, (1 - (q ^ (a' + i))⁻¹))⁻¹ * blockIdx q c a a' * ((q ^ (c * a * a'))⁻¹ * glVol q a) = 1 := by
  have hpos : ∀ n : ℕ, 0 < GlobalTheory.StdLoc.glVol q n := by
    intro n
    unfold GlobalTheory.StdLoc.glVol
    apply Finset.prod_pos
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have h1 : 1 < q ^ i := one_lt_pow₀ hq (by omega)
    have h2 : (q ^ i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hP : 0 < ∏ i ∈ Finset.Icc 1 a, (1 - (q ^ (a' + i))⁻¹) := by
    apply Finset.prod_pos
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have h1 : 1 < q ^ (a' + i) := one_lt_pow₀ hq (by omega)
    have h2 : (q ^ (a' + i))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have key : ∀ n : ℕ, GlobalTheory.StdLoc.glVol q (a' + n) =
      GlobalTheory.StdLoc.glVol q a' * ∏ i ∈ Finset.Icc 1 n, (1 - (q ^ (a' + i))⁻¹) := by
    intro n
    induction n with
    | zero => simp [GlobalTheory.StdLoc.glVol]
    | succ n ih =>
      unfold GlobalTheory.StdLoc.glVol at ih ⊢
      rw [← add_assoc, Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega),
        mul_assoc, add_assoc]
  have hq0 : 0 < q ^ (c * a * a') := pow_pos (by linarith) _
  have ha := hpos a
  have hb := hpos a'
  unfold GlobalTheory.StdLoc.blockIdx
  rw [add_comm a a', key a]
  generalize (∏ i ∈ Finset.Icc 1 a, (1 - (q ^ (a' + i))⁻¹)) = Pr at hP ⊢
  field_simp
