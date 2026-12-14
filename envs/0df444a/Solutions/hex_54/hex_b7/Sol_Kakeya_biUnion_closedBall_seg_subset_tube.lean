-- Prove2me | solution 1 for Kakeya.biUnion_closedBall_seg_subset_tube
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:58:49.235005+00:00
-- url     : https://prove2.me/submissions/15c173ef-4bac-4a6f-bc5b-99271218d8bf

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs
import Theorems.hex_d2.hex_62.Thm_Kakeya_abs_rotLin_apply_le
import Theorems.hex_60.hex_2b.Thm_Kakeya_mem_rect_iff

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma rotLin_apply (θ : ℝ) (x : Fin 2 → ℝ) :
    rotLin θ x = ![Real.cos θ * x 0 + Real.sin θ * x 1,
                   -Real.sin θ * x 0 + Real.cos θ * x 1] := by
  rw [rotLin, Matrix.toLin'_apply]
  ext i; fin_cases i <;>
    simp [rotM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end Kakeya
/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

namespace Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



/-- The rotation maps the direction `ψ` to the direction `ψ - φ`. -/
lemma rotLin_dirFi2 (φ ψ : ℝ) : rotLin φ (dirFi2 ψ) = dirFi2 (ψ - φ) := by
  ext i; fin_cases i <;>
    simp [rotLin_apply, dirFi2, Real.cos_sub, Real.sin_sub] <;> ring

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



lemma solution (a : Fin 2 → ℝ) {θ θ' h : ℝ} (hh : 0 < h)
    (hh4 : h ≤ 1 / 4) (hΔ : |θ - θ'| ≤ h) {A : Set ℝ}
    (hA : A ⊆ Set.Icc (-(3 / 8 : ℝ)) (3 / 8)) :
    (⋃ s ∈ A, Metric.closedBall (a + s • dirFi2 θ) (h / 4)) ⊆ tube h θ' a := by
  intro y hy
  obtain ⟨s, hsA, hys⟩ : ∃ s ∈ A, y ∈ Metric.closedBall (a + s • dirFi2 θ) (h / 4) := by
    simpa using hy
  rw [Metric.mem_closedBall] at hys
  have hs : |s| ≤ 3 / 8 := by
    have h1 := hA hsA; rw [Set.mem_Icc] at h1
    exact abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
  set w : Fin 2 → ℝ := y - (a + s • dirFi2 θ) with hw
  have hwn : ‖w‖ ≤ h / 4 := by rw [hw, ← dist_eq_norm]; exact hys
  have hwi : ∀ i : Fin 2, |w i| ≤ h / 4 := fun i =>
    le_trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm w i) hwn
  have hdec : rotLin θ' (y - a) = s • dirFi2 (θ - θ') + rotLin θ' w := by
    rw [hw]
    have : y - a = s • dirFi2 θ + (y - (a + s • dirFi2 θ)) := by abel
    rw [this, map_add, map_smul, rotLin_dirFi2]
  have hbound0 : |(rotLin θ' (y - a)) 0| ≤ 1 / 2 := by
    rw [hdec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirFi2, Matrix.cons_val_zero]
    have h2 : |s * Real.cos (θ - θ')| ≤ 3 / 8 := by
      rw [abs_mul]
      calc |s| * |Real.cos (θ - θ')| ≤ (3/8) * 1 :=
            mul_le_mul hs (Real.abs_cos_le_one _) (abs_nonneg _) (by norm_num)
        _ = 3 / 8 := by ring
    calc |s * Real.cos (θ - θ') + (rotLin θ' w) 0|
        ≤ |s * Real.cos (θ - θ')| + |(rotLin θ' w) 0| := abs_add_le _ _
      _ ≤ 3 / 8 + (|w 0| + |w 1|) := add_le_add h2 (abs_rotLin_apply_le θ' w 0)
      _ ≤ 3 / 8 + (h / 4 + h / 4) := add_le_add le_rfl (add_le_add (hwi 0) (hwi 1))
      _ ≤ 1 / 2 := by linarith
  have hbound1 : |(rotLin θ' (y - a)) 1| ≤ h := by
    rw [hdec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirFi2, Matrix.cons_val_one,
      Matrix.head_cons]
    have h2 : |s * Real.sin (θ - θ')| ≤ 3 / 8 * h := by
      rw [abs_mul]
      calc |s| * |Real.sin (θ - θ')| ≤ (3/8) * |θ - θ'| :=
            mul_le_mul hs Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)
        _ ≤ (3/8) * h := mul_le_mul_of_nonneg_left hΔ (by norm_num)
    calc |s * Real.sin (θ - θ') + (rotLin θ' w) 1|
        ≤ |s * Real.sin (θ - θ')| + |(rotLin θ' w) 1| := abs_add_le _ _
      _ ≤ 3 / 8 * h + (|w 0| + |w 1|) := add_le_add h2 (abs_rotLin_apply_le θ' w 1)
      _ ≤ 3 / 8 * h + (h / 4 + h / 4) := add_le_add le_rfl (add_le_add (hwi 0) (hwi 1))
      _ ≤ h := by linarith
  rw [tube, Set.mem_preimage, mem_rect_iff]
  exact ⟨hbound0, hbound1⟩
