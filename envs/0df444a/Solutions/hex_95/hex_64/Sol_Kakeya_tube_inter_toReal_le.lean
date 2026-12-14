-- Prove2me | solution 1 for Kakeya.tube_inter_toReal_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T14:08:00.964032+00:00
-- url     : https://prove2.me/submissions/92aa013c-204c-459c-9dfe-768ac448d347

/-
Kakeya/Harmonic.lean

The two analytic inputs for the row-sum bound of the tube matrix:
* the harmonic sum bound `∑_{d=1}^{N} 1/d ≤ 1 + log N`;
* the trigonometric lower bound `sin (π d / N) ≥ 2d/N` for `2d ≤ N`,
  which turns the angular separation of two directions into a bound on `1/|sin|`.
-/
import Mathlib
import Definitions.hex_e8.hex_95.Def_Kakeya_Strip_Defs
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs
import Theorems.hex_ef.hex_1c.Thm_Kakeya_sin_abs_lower
import Theorems.hex_24.hex_15.Thm_Kakeya_sin_pi_div_fin_ne
import Theorems.hex_96.hex_92.Thm_Kakeya_tube_inter_subset
import Theorems.hex_ee.hex_8e.Thm_Kakeya_volume_hstrip_inter_astrip_pos

open scoped BigOperators
open Finset

namespace Kakeya



/-- `1/min(a,b) ≤ 1/a + 1/b` for positive reals. -/
lemma inv_min_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ ≤ a⁻¹ + b⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (inv_nonneg.mpr hb.le)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (inv_nonneg.mpr ha.le)

end Kakeya
/-
Kakeya/Strip.lean

The planar two-strip area estimate.  Two strips of half-width `h` whose normals meet at
angle `ψ` intersect in a set of measure at most `2h · 2(h + |b| h)/|a|`, where `(a,b)` is the
normal of the second strip in coordinates where the first is horizontal.  This is the
geometric input to the tube-intersection bound (`Kakeya/Tube.lean`).
-/

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma astrip_neg (a b h u : ℝ) : astrip a b h u = astrip (-a) (-b) h (-u) := by
  ext p
  show |a * p 0 + b * p 1 - u| ≤ h ↔ |(-a) * p 0 + (-b) * p 1 - (-u)| ≤ h
  rw [show a * p 0 + b * p 1 - u = -((-a) * p 0 + (-b) * p 1 - (-u)) by ring, abs_neg]

/-- **Two-strip estimate.** Two strips of half-width `h`, the second with normal `(a,b)`
in coordinates where the first is horizontal, meet in a set of measure at most
`2h · 2(h + |b| h)/|a|`. -/
lemma volume_hstrip_inter_astrip {h a b t u : ℝ} (ha : a ≠ 0) (hh : 0 ≤ h) :
    volume (hstrip h t ∩ astrip a b h u)
      ≤ ENNReal.ofReal (2 * ((h + |b| * h) / |a|) * (2 * h)) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hpos' : 0 < -a := neg_pos.mpr hneg
    have key := volume_hstrip_inter_astrip_pos (t := t) (a := -a) (b := -b) (u := -u) hpos' hh
    simp only [abs_neg] at key
    rw [← astrip_neg a b h u] at key
    rw [abs_of_neg hneg]
    exact key
  · have h := volume_hstrip_inter_astrip_pos (t := t) (a := a) (b := b) (u := u) hpos hh
    rw [abs_of_pos hpos]
    exact h

end Kakeya
/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/

open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

namespace Kakeya



lemma det_rotLin (θ : ℝ) : LinearMap.det (rotLin θ) = 1 := by
  rw [rotLin, LinearMap.det_toLin', Matrix.det_fin_two]
  simp only [rotM, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf
  rw [Real.cos_sq_add_sin_sq]

lemma volume_rotLin (θ : ℝ) (A : Set (Fin 2 → ℝ)) : volume (rotLin θ '' A) = volume A := by
  rw [Measure.addHaar_image_linearMap (μ := volume) (f := rotLin θ) A, det_rotLin]
  simp

/-- **Two-tube bound.** Two tubes of length `1` and width `2h` whose directions differ by
`ψ` (with `sin ψ ≠ 0`) meet in a set of measure at most `2h · 2(h + |cos ψ| h)/|sin ψ|`. -/
lemma volume_tube_inter_le {h θ φ : ℝ} (a b : Fin 2 → ℝ)
    (hne : Real.sin (φ - θ) ≠ 0) (hh : 0 ≤ h) :
    volume (tube h θ a ∩ tube h φ b)
      ≤ ENNReal.ofReal (2 * ((h + |Real.cos (φ - θ)| * h) / |Real.sin (φ - θ)|) * (2 * h)) := by
  rw [← volume_rotLin θ (tube h θ a ∩ tube h φ b)]
  refine (measure_mono (tube_inter_subset a b)).trans ?_
  have := volume_hstrip_inter_astrip (h := h) (a := -Real.sin (φ - θ))
    (b := Real.cos (φ - θ)) (t := (rotLin θ a) 1) (u := (rotLin φ b) 1)
    (by simpa using hne) hh
  simpa using this

end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

open Kakeya



lemma solution {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    {i j : Fin N} (hij : i ≠ j) (a b : Fin 2 → ℝ) :
    (volume (tube h (Real.pi * (i : ℝ) / N) a ∩ tube h (Real.pi * (j : ℝ) / N) b)).toReal
      ≤ 4 * h ^ 2 * N * (1 / |(j : ℝ) - (i : ℝ)| + 1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|)) := by
  have hN' : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hh2 : (0 : ℝ) < h ^ 2 := pow_pos hh 2
  set m : ℝ := (j : ℝ) - (i : ℝ) with hm
  have hsub : Real.pi * (j : ℝ) / N - Real.pi * (i : ℝ) / N = Real.pi * m / N := by
    rw [hm]; ring
  have hsin_ne : Real.sin (Real.pi * m / N) ≠ 0 := by
    rw [hm]; exact sin_pi_div_fin_ne hN hij
  have habs_sin_pos : 0 < |Real.sin (Real.pi * m / N)| := abs_pos.mpr hsin_ne
  have hi1 : (i : ℝ) < N := by exact_mod_cast i.isLt
  have hj1 : (j : ℝ) < N := by exact_mod_cast j.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
  have hm0 : m ≠ 0 := by
    intro hc
    apply hij
    have : (j : ℝ) = (i : ℝ) := by rw [hm] at hc; linarith
    exact Fin.ext (by exact_mod_cast this.symm)
  have habsm_pos : 0 < |m| := abs_pos.mpr hm0
  have hi2 : (i : ℝ) ≤ (N : ℝ) - 1 := by
    have hnat : (i : ℕ) + 1 ≤ N := i.isLt
    have : ((i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hj2 : (j : ℝ) ≤ (N : ℝ) - 1 := by
    have hnat : (j : ℕ) + 1 ≤ N := j.isLt
    have : ((j : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hnat
    linarith
  have hmN : |m| ≤ N := by rw [hm, abs_le]; constructor <;> linarith
  have hmN1 : |m| ≤ (N : ℝ) - 1 := by rw [hm, abs_le]; constructor <;> linarith
  have hNm_pos : 0 < (N : ℝ) - |m| := by linarith
  have hmin_pos : 0 < min |m| ((N : ℝ) - |m|) := lt_min habsm_pos hNm_pos
  -- the tube bound
  have hmain := volume_tube_inter_le (h := h) (θ := Real.pi * (i : ℝ) / N)
    (φ := Real.pi * (j : ℝ) / N) a b (by rw [hsub]; exact hsin_ne) hh.le
  rw [hsub] at hmain
  -- arithmetic
  have hX1 : 2 * ((h + |Real.cos (Real.pi * m / N)| * h) / |Real.sin (Real.pi * m / N)|) * (2 * h)
      ≤ 8 * h ^ 2 / |Real.sin (Real.pi * m / N)| := by
    have hc : |Real.cos (Real.pi * m / N)| ≤ 1 := Real.abs_cos_le_one _
    have heq : 2 * ((h + |Real.cos (Real.pi * m / N)| * h) / |Real.sin (Real.pi * m / N)|) * (2 * h)
        = 4 * h ^ 2 * (1 + |Real.cos (Real.pi * m / N)|)
            / |Real.sin (Real.pi * m / N)| := by
      field_simp
      ring
    have hle : 4 * h ^ 2 * (1 + |Real.cos (Real.pi * m / N)|) ≤ 8 * h ^ 2 := by
      nlinarith [hc, hh.le, sq_nonneg h]
    rw [heq, div_le_div_iff₀ habs_sin_pos habs_sin_pos]
    exact mul_le_mul_of_nonneg_right hle habs_sin_pos.le
  have hsin_ge := sin_abs_lower hN (m := m) hmN
  rw [div_le_iff₀ hN'] at hsin_ge
  have hX2 : 8 * h ^ 2 / |Real.sin (Real.pi * m / N)|
      ≤ 4 * h ^ 2 * N / min |m| ((N : ℝ) - |m|) := by
    rw [div_le_div_iff₀ habs_sin_pos hmin_pos]
    nlinarith [hsin_ge, hmin_pos, hh2, hN']
  have hX3 : 4 * h ^ 2 * N / min |m| ((N : ℝ) - |m|)
      ≤ 4 * h ^ 2 * N * (1 / |m| + 1 / ((N : ℝ) - |m|)) := by
    have hinv := inv_min_le |m| ((N : ℝ) - |m|) habsm_pos hNm_pos
    have := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ 4 * h ^ 2 * N)
    calc 4 * h ^ 2 * N / min |m| ((N : ℝ) - |m|)
        = 4 * h ^ 2 * N * (min |m| ((N : ℝ) - |m|))⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ 4 * h ^ 2 * N * (1 / |m| + 1 / ((N : ℝ) - |m|)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [one_div] using hinv
  have hY : 0 ≤ 4 * h ^ 2 * N * (1 / |m| + 1 / ((N : ℝ) - |m|)) := by positivity
  have hfin : volume (tube h (Real.pi * (i : ℝ) / N) a ∩ tube h (Real.pi * (j : ℝ) / N) b)
      ≤ ENNReal.ofReal (4 * h ^ 2 * N * (1 / |m| + 1 / ((N : ℝ) - |m|))) := by
    refine hmain.trans ?_
    rw [ENNReal.ofReal_le_ofReal_iff hY]
    exact le_trans hX1 (le_trans hX2 hX3)
  calc (volume (tube h (Real.pi * (i : ℝ) / N) a ∩ tube h (Real.pi * (j : ℝ) / N) b)).toReal
      ≤ (ENNReal.ofReal (4 * h ^ 2 * N * (1 / |m| + 1 / ((N : ℝ) - |m|)))).toReal :=
        (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin)
          ENNReal.ofReal_ne_top).mpr hfin
    _ = 4 * h ^ 2 * N * (1 / |m| + 1 / ((N : ℝ) - |m|)) := ENNReal.toReal_ofReal hY
    _ = 4 * h ^ 2 * N * (1 / |(j : ℝ) - (i : ℝ)| + 1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|)) := by
        rw [hm]
