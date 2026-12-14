-- Prove2me | solution 1 for Kakeya.row_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:08:50.937913+00:00
-- url     : https://prove2.me/submissions/ab9988df-1f11-4912-b9c4-d4a68ec6b206

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib
import Definitions.hex_53.hex_87.Def_Kakeya_RowSum_Defs
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs
import Theorems.hex_99.hex_d1.Thm_Kakeya_Hsum_eq_Icc
import Theorems.hex_eb.hex_e8.Thm_Kakeya_sum_fin_dist_le
import Theorems.hex_e3.hex_08.Thm_Kakeya_sum_inv_sub_abs_sub_le
import Theorems.hex_95.hex_64.Thm_Kakeya_tube_inter_toReal_le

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

end Kakeya
/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma Hsum_eq_harmonic (N : ℕ) : Hsum N = (harmonic N : ℝ) := by
  simp [Hsum, harmonic, Rat.cast_sum, Rat.cast_inv]

lemma Hsum_le (N : ℕ) : Hsum N ≤ 1 + Real.log N := by
  rw [Hsum_eq_harmonic]; exact harmonic_le_one_add_log N

/-- The `ℕ`-distance, cast to `ℝ`, is the absolute value of the difference. -/
lemma natCast_dist (j i : ℕ) : ((Nat.dist j i : ℕ) : ℝ) = |(j : ℝ) - (i : ℝ)| := by
  rcases le_total j i with h | h
  · have hR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
    rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hR), neg_sub]
  · have hR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
    rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr hR)]

/-- `∑_{j : Fin N} 1/|j - i| ≤ 2 ∑_{k ∈ Icc 1 N} 1/k`. -/
lemma sum_inv_abs_sub_le {N : ℕ} (i : Fin N) :
    ∑ j : Fin N, (|(j : ℝ) - (i : ℝ)|)⁻¹ ≤ 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
  have h := sum_fin_dist_le i (fun k : ℕ => (k : ℝ)⁻¹) (fun k _ => by positivity)
  simp only [Nat.cast_zero, inv_zero, zero_add] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natCast_dist]

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



theorem solution {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h) (a : Fin N → Fin 2 → ℝ)
    (i : Fin N) :
    ∑ j : Fin N, (volume (tube h (Real.pi * (i : ℝ) / N) (a i)
        ∩ tube h (Real.pi * (j : ℝ) / N) (a j))).toReal
      ≤ 2 * h + 20 * h ^ 2 * N * (1 + Real.log N) := by
  classical
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  set f : Fin N → ℝ := fun j => (volume (tube h (Real.pi * (i : ℝ) / N) (a i)
      ∩ tube h (Real.pi * (j : ℝ) / N) (a j))).toReal with hf
  set T : ℝ := ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ with hT
  have hTnn : 0 ≤ T := Finset.sum_nonneg (fun k _ => by positivity)
  have hdiag : f i = 2 * h := by
    have h1 : f i = (volume (tube h (Real.pi * (i : ℝ) / N) (a i)
        ∩ tube h (Real.pi * (i : ℝ) / N) (a i))).toReal := rfl
    rw [h1, Set.inter_self, volume_tube, ENNReal.toReal_ofReal (by linarith)]
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i), hdiag]
  have hmain : ∑ j ∈ Finset.univ.erase i, f j
      ≤ 4 * h ^ 2 * N * (∑ j ∈ Finset.univ.erase i, (1 / |(j : ℝ) - (i : ℝ)|)
        + ∑ j ∈ Finset.univ.erase i, (1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|))) := by
    have hpt : ∀ j ∈ Finset.univ.erase i, f j
        ≤ 4 * h ^ 2 * N * (1 / |(j : ℝ) - (i : ℝ)| + 1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|)) := by
      intro j hj
      rw [Finset.mem_erase] at hj
      exact tube_inter_toReal_le hN hh (fun hc => hj.1 hc.symm) (a i) (a j)
    calc ∑ j ∈ Finset.univ.erase i, f j
        ≤ ∑ j ∈ Finset.univ.erase i,
            4 * h ^ 2 * N * (1 / |(j : ℝ) - (i : ℝ)| + 1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|)) :=
          Finset.sum_le_sum hpt
      _ = 4 * h ^ 2 * N * (∑ j ∈ Finset.univ.erase i,
            (1 / |(j : ℝ) - (i : ℝ)| + 1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|))) := by
          rw [Finset.mul_sum]
      _ = 4 * h ^ 2 * N * (∑ j ∈ Finset.univ.erase i, (1 / |(j : ℝ) - (i : ℝ)|)
            + ∑ j ∈ Finset.univ.erase i, (1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|))) := by
          rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.univ.erase i, (1 / |(j : ℝ) - (i : ℝ)|) ≤ 2 * T := by
    have hsub : ∑ j ∈ Finset.univ.erase i, (1 / |(j : ℝ) - (i : ℝ)|)
        ≤ ∑ j : Fin N, (1 / |(j : ℝ) - (i : ℝ)|) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun j _ _ => by positivity)
    refine le_trans hsub ?_
    have := sum_inv_abs_sub_le i
    simpa [one_div, hT] using this
  have h2 : ∑ j ∈ Finset.univ.erase i, (1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|)) ≤ 3 * T := by
    have hsub : ∑ j ∈ Finset.univ.erase i, (1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|))
        ≤ ∑ j : Fin N, (1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun j _ _ => by
        rw [one_div]
        refine inv_nonneg.mpr ?_
        have hj1 : (j : ℝ) < (N : ℝ) := by exact_mod_cast j.isLt
        have hi1 : (i : ℝ) < (N : ℝ) := by exact_mod_cast i.isLt
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
        have habs : |(j : ℝ) - (i : ℝ)| < (N : ℝ) := by
          rw [abs_lt]; constructor <;> linarith
        linarith)
    refine le_trans hsub ?_
    have := sum_inv_sub_abs_sub_le i
    simpa [one_div, hT] using this
  have hTlog : T ≤ 1 + Real.log N := by
    rw [hT, ← Hsum_eq_Icc]; exact Hsum_le N
  have h4nn : 0 ≤ 20 * h ^ 2 * N := by nlinarith [sq_nonneg h, hN'.le]
  have hAB : ∑ j ∈ Finset.univ.erase i, 1 / |(j : ℝ) - (i : ℝ)|
      + ∑ j ∈ Finset.univ.erase i, 1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|) ≤ 5 * T := by linarith
  have hS : ∑ j ∈ Finset.univ.erase i, f j ≤ 20 * h ^ 2 * N * T := by
    refine le_trans hmain ?_
    calc 4 * h ^ 2 * (N : ℝ) * (∑ j ∈ Finset.univ.erase i, 1 / |((j : ℝ) - (i : ℝ))|
            + ∑ j ∈ Finset.univ.erase i, 1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|))
        ≤ 4 * h ^ 2 * (N : ℝ) * (5 * T) :=
          mul_le_mul_of_nonneg_left hAB (by nlinarith [sq_nonneg h, hN'.le])
      _ = 20 * h ^ 2 * (N : ℝ) * T := by ring
  have hT2 : 20 * h ^ 2 * (N : ℝ) * T ≤ 20 * h ^ 2 * (N : ℝ) * (1 + Real.log ↑N) :=
    mul_le_mul_of_nonneg_left hTlog h4nn
  linarith
