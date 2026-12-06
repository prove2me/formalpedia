-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.PKLt1.sq_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:55:29.938024+00:00
-- url     : https://prove2.me/submissions/44990b9e-36c4-41f1-bda3-a4c74a7bc96f

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a9.hex_5e.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentZeroOfLevel
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.PKLt1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {m k : ℕ}
theorem solution {D C : ℝ} (hD : 0 < D) (M m : ℕ) (hm : 0 < m) :
    (C * min 1 (D ^ (-(m : ℝ)⁻¹)) ^ M) ^ 2 = C ^ 2 * min D D⁻¹ ^ ((M : ℝ) / m) * D ^ (-((M : ℝ) / m)) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  rw [mul_pow, ← pow_mul, mul_assoc]
  congr 1
  by_cases h1 : 1 ≤ D
  · have hDinv : D⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have hDinv_le : D⁻¹ ≤ D := hDinv.trans h1
    have hpow_le : D ^ (-(m : ℝ)⁻¹) ≤ 1 := by
      rw [Real.rpow_neg hD.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow h1 (by positivity))
    rw [min_eq_right hpow_le, min_eq_right hDinv_le, Real.inv_rpow hD.le, ← Real.rpow_neg hD.le,
      ← Real.rpow_add hD, ← Real.rpow_natCast, ← Real.rpow_mul hD.le]
    congr 1
    push_cast
    ring
  · have hlt : D < 1 := lt_of_not_ge h1
    have hDinv : 1 ≤ D⁻¹ := (one_le_inv₀ hD).mpr hlt.le
    have hD_le : D ≤ D⁻¹ := hlt.le.trans hDinv
    have h1_le_pow : 1 ≤ D ^ (-(m : ℝ)⁻¹) := by
      rw [Real.rpow_neg hD.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hD _)).mpr (Real.rpow_le_one hD.le hlt.le (by positivity))
    rw [min_eq_left h1_le_pow, one_pow, min_eq_left hD_le, ← Real.rpow_add hD]
    simp
