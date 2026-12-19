-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.finitePowerNorm_convex
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T00:06:55.996599+00:00
-- url     : https://prove2.me/submissions/6dac1172-c98a-4357-b3ee-2be2af7647db

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Theorems.hex_77.hex_99.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_finitePowerNorm_antitone

open Finset NNReal
namespace HlawkaDiagonal_v1
variable {ι : Type*} (s : Finset ι)
namespace NNReal
private theorem lyapunov_inequality (w f : ι → ℝ≥0) {p q θ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) :
    ∑ i ∈ s, w i * f i ^ (θ * p + (1 - θ) * q) ≤
      (∑ i ∈ s, w i * f i ^ p) ^ θ * (∑ i ∈ s, w i * f i ^ q) ^ (1 - θ) := by
  obtain rfl | hθ₀ := hθ₀.eq_or_lt
  · simp
  obtain rfl | hθ₁ := hθ₁.eq_or_lt
  · simp
  have hθ₁' := sub_pos.2 hθ₁
  convert inner_le_Lp_mul_Lq s (fun i ↦ (w i * f i ^ p) ^ θ) (fun i ↦ (w i * f i ^ q) ^ (1 - θ))
    (.inv_one_sub_inv hθ₀ hθ₁) using 2 with i
  · rw [mul_rpow, mul_rpow, ← rpow_mul, ← rpow_mul, mul_mul_mul_comm,
      ← rpow_add_of_nonneg _ hθ₀.le hθ₁'.le, add_sub_cancel, rpow_one,
      ← rpow_add_of_nonneg _ (by positivity) (by positivity), mul_comm p, mul_comm q]
  all_goals simp [← rpow_mul, hθ₀.ne', hθ₁'.ne']
end NNReal
namespace Real
variable {f : ι → ℝ} {p q : ℝ}
private theorem lyapunov_inequality_of_nonneg {w : ι → ℝ} {θ : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hp : 0 ≤ p) (hq : 0 ≤ q) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    ∑ i ∈ s, w i * f i ^ (θ * p + (1 - θ) * q) ≤
      (∑ i ∈ s, w i * f i ^ p) ^ θ * (∑ i ∈ s, w i * f i ^ q) ^ (1 - θ) := by
  simpa +contextual [hw, hf, ← NNReal.coe_le_coe] using
    NNReal.lyapunov_inequality s (fun i ↦ (w i).toNNReal) (fun i ↦ (f i).toNNReal) hp hq hθ₀ hθ₁
end Real
end HlawkaDiagonal_v1

namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
open _root_.HlawkaSchatten.DiagonalConstruction
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction

theorem solution {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ConvexOn ℝ (Set.Ioi 0) (fun p : ℝ => lpNorm p v) := by
  classical
  have hordered {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      lpNorm (a * p + b * q) v ≤ a * lpNorm p v + b * lpNorm q v := by
    let r := a * p + b * q
    have hpr : p ≤ r := by
      calc
        p = a * p + b * p := by rw [← add_mul, hab, one_mul]
        _ ≤ r := add_le_add le_rfl (mul_le_mul_of_nonneg_left hpq hb)
    have hr : 0 < r := hp.trans_le hpr
    have ha1 : a ≤ 1 := by linarith only [hb, hab]
    have hba : b = 1 - a := by linarith only [hab]
    have hSp : 0 ≤ ∑ i, ‖v i‖ ^ p :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) p)
    have hSq : 0 ≤ ∑ i, ‖v i‖ ^ q :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) q)
    have hm := Real.lyapunov_inequality_of_nonneg
      (s := Finset.univ) (w := fun _ => (1 : ℝ)) (f := fun i => ‖v i‖)
      (by intro i hi; norm_num) (fun i _ => norm_nonneg (v i)) hp.le hq.le ha ha1
    simp only [one_mul, ← hba] at hm
    have hSr : 0 ≤ ∑ i, ‖v i‖ ^ r :=
      Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (norm_nonneg (v i)) r)
    have hroot := Real.rpow_le_rpow hSr hm (one_div_nonneg.mpr hr.le)
    have hpower (x : ℝ) (hx : 0 ≤ x) (u w : ℝ) (hu : u ≠ 0) :
        (x ^ w) ^ (1 / r) = (x ^ (1 / u)) ^ (w * u / r) := by
      rw [← Real.rpow_mul hx, ← Real.rpow_mul hx]
      congr 1
      field_simp [hu, hr.ne']
      <;> ring
    rw [Real.mul_rpow (Real.rpow_nonneg hSp a) (Real.rpow_nonneg hSq b),
      hpower _ hSp p a hp.ne', hpower _ hSq q b hq.ne'] at hroot
    change lpNorm r v ≤ lpNorm p v ^ (a * p / r) * lpNorm q v ^ (b * q / r) at hroot
    let A := a * p / r
    let B := b * q / r
    have hA : 0 ≤ A := div_nonneg (mul_nonneg ha hp.le) hr.le
    have hB : 0 ≤ B := div_nonneg (mul_nonneg hb hq.le) hr.le
    have hAB : A + B = 1 := by
      dsimp [A, B]
      rw [← add_div]
      exact div_self hr.ne'
    have hAa : A ≤ a := by
      apply (div_le_iff₀ hr).mpr
      exact mul_le_mul_of_nonneg_left hpr ha
    have hnorm : lpNorm q v ≤ lpNorm p v := finitePowerNorm_antitone v hp hq hpq
    have hgeom := Real.geom_mean_le_arith_mean2_weighted hA hB
      (lpNorm_nonneg p v) (lpNorm_nonneg q v) hAB
    have hlast : A * lpNorm p v + B * lpNorm q v ≤ a * lpNorm p v + b * lpNorm q v := by
      have hB' : B = 1 - A := by linarith only [hAB]
      have hm := mul_nonneg (sub_nonneg.mpr hAa) (sub_nonneg.mpr hnorm)
      rw [hB', hba]
      nlinarith only [hm]
    exact hroot.trans (hgeom.trans hlast)
  refine ⟨convex_Ioi _, ?_⟩
  intro p hp q hq a b ha hb hab
  change lpNorm (a * p + b * q) v ≤ a * lpNorm p v + b * lpNorm q v
  rcases le_total p q with hpq | hqp
  · exact hordered hp hq hpq ha hb hab
  · simpa only [add_comm] using hordered hq hp hqp hb ha (by linarith only [hab])
