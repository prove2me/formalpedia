-- Prove2me | solution 1 for Kakeya.operator_bound
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:09:56.731234+00:00
-- url     : https://prove2.me/submissions/e6039e0d-ea2c-4322-9a27-6a65f0475920

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs
import Theorems.hex_b3.hex_20.Thm_Kakeya_operator_bound_general
import Theorems.hex_a3.hex_60.Thm_Kakeya_row_sum_le

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma det_rotLin (θ : ℝ) : LinearMap.det (rotLin θ) = 1 := by
  rw [rotLin, LinearMap.det_toLin', Matrix.det_fin_two]
  simp only [rotM, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  rw [Real.cos_sq_add_sin_sq]

lemma volume_image_add (c : Fin 2 → ℝ) (A : Set (Fin 2 → ℝ)) :
    volume ((fun x => x + c) '' A) = volume A := by
  have key : (fun x : Fin 2 → ℝ => x + c) '' A = (fun x : Fin 2 → ℝ => -c + x) ⁻¹' A := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy
      exact ⟨-c + y, hy, by abel⟩
  rw [key]
  exact measure_preimage_add volume (-c) A

lemma volume_rect (h : ℝ) : volume (rect h) = ENNReal.ofReal (2 * h) := by
  rw [rect, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (1/2 : ℝ) - -(1/2) = 1 by norm_num, ENNReal.ofReal_one, one_mul,
    show h - -h = 2 * h by ring]

lemma tube_eq (h θ : ℝ) (a : Fin 2 → ℝ) :
    tube h θ a = rotLin θ ⁻¹' ((fun y => y + rotLin θ a) '' rect h) := by
  ext p
  simp only [tube, mem_preimage]
  constructor
  · intro hp
    exact ⟨rotLin θ p - rotLin θ a, by rw [← map_sub]; exact hp, by abel⟩
  · rintro ⟨y, hy, hy'⟩
    beta_reduce at hy'
    rw [map_sub, ← hy', add_sub_cancel_right]
    exact hy

lemma volume_tube (h θ : ℝ) (a : Fin 2 → ℝ) :
    volume (tube h θ a) = ENNReal.ofReal (2 * h) := by
  rw [tube_eq, Measure.addHaar_preimage_linearMap (μ := volume) (f := rotLin θ)
    (by rw [det_rotLin]; norm_num), det_rotLin]
  simp only [inv_one, abs_one, ENNReal.ofReal_one, one_mul]
  rw [volume_image_add, volume_rect]

/-- The rotation is continuous. -/
lemma continuous_rotLin (θ : ℝ) : Continuous (rotLin θ) := by fun_prop

/-- A tube is a measurable set. -/
lemma measurableSet_tube (h θ : ℝ) (a : Fin 2 → ℝ) : MeasurableSet (tube h θ a) := by
  rw [tube, rect]
  exact measurableSet_Icc.preimage
    ((continuous_rotLin θ).comp (continuous_id.sub continuous_const)).measurable

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Finset

open Kakeya



theorem solution {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    (a : Fin N → Fin 2 → ℝ) (S : Set (Fin 2 → ℝ)) (hS : MeasurableSet S) :
    ∑ i : Fin N, (volume (tube h (Real.pi * (i : ℝ) / N) (a i) ∩ S)) ^ 2
      ≤ ENNReal.ofReal (2 * (2 * h + 20 * h ^ 2 * N * (1 + Real.log N))) * volume S := by
  classical
  set R : ℝ := 2 * h + 20 * h ^ 2 * N * (1 + Real.log N) with hR
  have hfin : ∀ i j : Fin N,
      volume (tube h (Real.pi * (i : ℝ) / N) (a i)
        ∩ tube h (Real.pi * (j : ℝ) / N) (a j)) ≠ ⊤ := by
    intro i j
    have hle : volume (tube h (Real.pi * (i : ℝ) / N) (a i)
        ∩ tube h (Real.pi * (j : ℝ) / N) (a j))
        ≤ ENNReal.ofReal (2 * h) := by
      calc volume (tube h (Real.pi * (i : ℝ) / N) (a i)
            ∩ tube h (Real.pi * (j : ℝ) / N) (a j))
          ≤ volume (tube h (Real.pi * (i : ℝ) / N) (a i)) := measure_mono inter_subset_left
        _ = ENNReal.ofReal (2 * h) := volume_tube h _ (a i)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hM : ∀ i : Fin N,
      ∑ j : Fin N, volume (tube h (Real.pi * (i : ℝ) / N) (a i)
        ∩ tube h (Real.pi * (j : ℝ) / N) (a j)) ≤ ENNReal.ofReal R := by
    intro i
    have hsum : ∑ j : Fin N, volume (tube h (Real.pi * (i : ℝ) / N) (a i)
          ∩ tube h (Real.pi * (j : ℝ) / N) (a j))
        = ENNReal.ofReal (∑ j : Fin N, (volume (tube h (Real.pi * (i : ℝ) / N) (a i)
          ∩ tube h (Real.pi * (j : ℝ) / N) (a j))).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => ENNReal.toReal_nonneg)]
      exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_toReal (hfin i j)).symm
    rw [hsum, hR]
    exact ENNReal.ofReal_le_ofReal (row_sum_le hN hh a i)
  have hmain := operator_bound_general volume
    (fun i : Fin N => tube h (Real.pi * (i : ℝ) / N) (a i))
    (fun i => measurableSet_tube _ _ _) S hS (ENNReal.ofReal R) hM
  refine hmain.trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
