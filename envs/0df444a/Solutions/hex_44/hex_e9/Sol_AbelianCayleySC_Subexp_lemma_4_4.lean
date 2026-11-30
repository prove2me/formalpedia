-- Prove2me | solution 1 for AbelianCayleySC.Subexp.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T16:59:58.834452+00:00
-- url     : https://prove2.me/submissions/e6597db1-cc4d-4cb4-abab-31b0ba414859

import Definitions.hex_e2.hex_6d.Def_AbelianCayleySC_Subexp_Cayley
import Definitions.hex_0c.hex_9c.Def_AbelianCayleySC_Subexp_RegularGraph
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open Finset
namespace AbelianCayleySC.Subexp

/-- **Lemma 4.4** (p.10). For integers `b ≥ 2`, `m ≥ 1` and every non-negative integer `t`,
`|t|_m / m ≤ (b/4)(1 − cos(2πt/m)) + |bt|_m / (bm)`. -/
theorem _root_.solution (b m : ℕ) (hb : 2 ≤ b) (hm : 0 < m) (t : ℕ) :
    modDist (m : ℝ) (t : ℝ) / (m : ℝ) ≤
      (b : ℝ) / 4 * (1 - Real.cos (2 * Real.pi * (t : ℝ) / (m : ℝ))) +
        modDist (m : ℝ) ((b : ℝ) * (t : ℝ)) / ((b : ℝ) * (m : ℝ)) := by
  classical
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hb' : 0 < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have closest (z : ℝ) (r : ℤ) (hr : |z - (r : ℝ)| ≤ 1/2) (k : ℤ) :
      |z - (r : ℝ)| ≤ |z - (k : ℝ)| := by
    by_cases he : r = k
    · simp [he]
    have hi : (1 : ℤ) ≤ |r-k| := by
      have hpos : 0 < |r-k| := abs_pos.mpr (sub_ne_zero.mpr he)
      omega
    have hR : (1 : ℝ) ≤ |(r : ℝ) - (k : ℝ)| := by exact_mod_cast hi
    have htri : |(r : ℝ) - (k : ℝ)| ≤ |z - (k : ℝ)| + |z - (r : ℝ)| := by
      calc
        _ = |(z - (k : ℝ)) - (z - (r : ℝ))| := by congr 1 <;> ring
        _ ≤ _ := abs_sub _ _
    linarith only [hR,htri,hr]
  have md (q a : ℝ) (hq : 0 < q) (r : ℤ) (hr : |a/q - (r : ℝ)| ≤ 1/2) :
      modDist q a = q * |a/q - (r : ℝ)| := by
    have he (k : ℤ) : |a - (k : ℝ) * q| = q * |a/q - (k : ℝ)| := by
      rw [show a - (k : ℝ)*q = q*(a/q - (k : ℝ)) by field_simp [hq.ne'] <;> ring,
        abs_mul, abs_of_pos hq]
    have hB : BddBelow (Set.range (fun k : ℤ => |a - (k : ℝ)*q|)) :=
      ⟨0, by rintro _ ⟨k,rfl⟩; exact abs_nonneg _⟩
    unfold modDist
    refine le_antisymm ((ciInf_le hB r).trans_eq (he r)) (le_ciInf fun k => ?_)
    rw [he]
    exact mul_le_mul_of_nonneg_left (closest (a/q) r hr k) hq.le
  let r : ℤ := round ((t : ℝ)/m)
  let y : ℝ := (t : ℝ)/m - (r : ℝ)
  have hy : |y| ≤ 1/2 := abs_sub_round ((t : ℝ)/m)
  have hnormalize : modDist (m : ℝ) (t : ℝ) / (m : ℝ) = |y| := by
    rw [md _ _ hm' r hy]
    change (m : ℝ) * |y| / (m : ℝ) = |y|
    field_simp [hm'.ne']
  rw [hnormalize]
  by_cases hsmall : |(b : ℝ)*y| ≤ 1/2
  · let k : ℤ := (b : ℤ)*r
    have hk : (b : ℝ)*(t : ℝ)/(m : ℝ) - (k : ℝ) = (b : ℝ)*y := by
      simp [k,y, Int.cast_mul]
      ring
    have hnear : |(b : ℝ)*(t : ℝ)/(m : ℝ) - (k : ℝ)| ≤ 1/2 := by
      rwa [hk]
    rw [md _ _ hm' k hnear, hk, abs_mul, abs_of_pos hb']
    have he : (m : ℝ)*((b : ℝ)*|y|)/((b : ℝ)*(m : ℝ)) = |y| := by
      field_simp [hm'.ne',hb'.ne'] <;> ring
    rw [he]
    have hnon : 0 ≤ (b : ℝ)/4 * (1-Real.cos (2*Real.pi*(t : ℝ)/m)) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))
    linarith only [hnon]
  · have hangle : |2*Real.pi*y| ≤ Real.pi := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi)]
      exact (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq (by ring)
    have hcos := Real.cos_le_one_sub_mul_cos_sq hangle
    have hshift : Real.cos (2*Real.pi*y) = Real.cos (2*Real.pi*(t : ℝ)/m) := by
      rw [show 2*Real.pi*y = 2*Real.pi*(t : ℝ)/m - (r : ℝ)*(2*Real.pi) by dsimp [y]; ring,
        Real.cos_sub_int_mul_two_pi]
    rw [hshift] at hcos
    have hrw : 2/Real.pi^2*(2*Real.pi*y)^2 = 8*|y|^2 := by
      rw [sq_abs]
      field_simp [Real.pi_pos.ne'] <;> ring
    rw [hrw] at hcos
    have hbig : 1 ≤ 2*(b : ℝ)*|y| := by
      push Not at hsmall
      rw [abs_mul, abs_of_pos hb'] at hsmall
      linarith only [hsmall]
    have hfirst := mul_le_mul_of_nonneg_right hbig (abs_nonneg y)
    have hsecond := mul_le_mul_of_nonneg_left
      (show 8*|y|^2 ≤ 1-Real.cos (2*Real.pi*(t : ℝ)/m) by linarith only [hcos])
      (by positivity : 0 ≤ (b : ℝ)/4)
    have hrem : 0 ≤ modDist (m : ℝ) ((b : ℝ)*(t : ℝ))/((b : ℝ)*(m : ℝ)) :=
      div_nonneg (le_ciInf fun _ => abs_nonneg _) (by positivity)
    linarith only [hfirst,hsecond,hrem]


end AbelianCayleySC.Subexp
