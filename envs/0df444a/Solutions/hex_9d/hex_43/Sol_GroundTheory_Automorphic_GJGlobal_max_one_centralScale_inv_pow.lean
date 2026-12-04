-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.max_one_centralScale_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:40.988661+00:00
-- url     : https://prove2.me/submissions/8d954c7e-59da-4c3b-92a6-e5bc5705cc1f

import Mathlib
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_5a.hex_3a.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLatticeBounds
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (t : {r : ℝ // 0 < r}) (M : ℕ) :
    (max 1 (centralScale (K := K) n t)⁻¹) ^ M =
      (max 1 (t : ℝ)⁻¹) ^ ((M : ℝ) * ((n * Module.finrank ℚ K : ℝ))⁻¹) := by
  set e : ℝ := ((n * Module.finrank ℚ K : ℝ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (by positivity)
  have ht0 : (0 : ℝ) ≤ (t : ℝ)⁻¹ := inv_nonneg.2 t.2.le
  have h1 : (centralScale (K := K) n t)⁻¹ = ((t : ℝ)⁻¹) ^ e := by
    rw [centralScale, Real.inv_rpow t.2.le]
  have h2 : max 1 (((t : ℝ)⁻¹) ^ e) = (max 1 (t : ℝ)⁻¹) ^ e := by
    by_cases h : 1 ≤ (t : ℝ)⁻¹
    · rw [max_eq_right h, max_eq_right (Real.one_le_rpow h he0)]
    · push Not at h
      rw [max_eq_left h.le, Real.one_rpow, max_eq_left (Real.rpow_le_one ht0 h.le he0)]
  rw [h1, h2, ← Real.rpow_natCast, ← Real.rpow_mul (zero_le_one.trans (le_max_left _ _)), mul_comm]
end GroundTheory.Automorphic.GJGlobal
