-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.norm_mul_qs_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:59:44.491086+00:00
-- url     : https://prove2.me/submissions/0646de6c-c813-4b84-9294-5a2bab6faf2d

import Mathlib
import Definitions.hex_c7.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEngine
import Definitions.hex_16.hex_45.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDual
import Definitions.hex_dc.hex_bc.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLFourier
import Definitions.hex_4a.hex_ee.Def_GroundTheory_AutomorphicForms_GL2_GJStandardL
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.GJStandardL
theorem _root_.solution {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (c : ℂ) {s₀ t : ℂ} (h : ‖c * qs F s₀‖ < 1) (ht : s₀.re + 2 ≤ t.re) :
    ‖c * qs F t‖ ≤ ((LocalField.residueCard F : ℝ) ^ (2 : ℝ))⁻¹ := by
  set q : ℝ := (LocalField.residueCard F : ℝ) with hq
  have hq1 : 1 < q := by
    rw [hq]
    exact_mod_cast LocalField.one_lt_residueCard (K := F)
  have hq0 : 0 < q := by linarith
  have hnorm : ∀ u : ℂ, ‖qs F u‖ = q ^ (-u.re) := fun u ↦ by
    rw [qs, show ((LocalField.residueCard F : ℕ) : ℂ) = ((q : ℝ) : ℂ) by rw [hq]; push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re]
  rw [norm_mul, hnorm] at h ⊢
  have hsplit : q ^ (-t.re) = q ^ (-s₀.re) * q ^ (-(t.re - s₀.re)) := by
    rw [← Real.rpow_add hq0]
    ring_nf
  have hle : q ^ (-(t.re - s₀.re)) ≤ q ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq1.le (by linarith)
  rw [hsplit, ← mul_assoc, Real.rpow_neg hq0.le 2] at *
  calc ‖c‖ * q ^ (-s₀.re) * q ^ (-(t.re - s₀.re)) ≤ 1 * (q ^ (2 : ℝ))⁻¹ := by
        refine mul_le_mul h.le hle (by positivity) zero_le_one
    _ = (q ^ (2 : ℝ))⁻¹ := one_mul _
end GroundTheory.Automorphic.GJStandardL
