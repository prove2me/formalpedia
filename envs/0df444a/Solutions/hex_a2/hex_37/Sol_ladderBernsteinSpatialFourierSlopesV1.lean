-- Prove2me | solution 1 for ladderBernsteinSpatialFourierSlopesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:42:00.623259+00:00
-- url     : https://prove2.me/submissions/72171b6f-6377-40bc-9ee7-f8cb92b61387

import Theorems.hex_17.hex_06.Thm_killedLadderFourierJumpRateIsSublinearV1
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

theorem solution
    (κ : ℂ → ℂ) (η d : ℝ) (ν : Measure ℝ)
    (hν : Integrable (fun x : ℝ => min (1:ℝ) |x|) (ν.restrict (Ioi 0)))
    (hκ : ∀ z : ℂ, 0 ≤ z.re → κ z = (η:ℂ) +
      ((d:ℂ)*z + ∫ x in Ioi (0:ℝ), (1-Complex.exp (-z*(x:ℂ))) ∂ν)) :
    Tendsto (fun θ : ℝ => κ (-Complex.I*(θ:ℂ)) / (θ:ℂ)) atTop
      (𝓝 (-Complex.I*(d:ℂ))) ∧
    Tendsto (fun θ : ℝ => κ (Complex.I*(θ:ℂ)) / (θ:ℂ)) atTop
      (𝓝 (Complex.I*(d:ℂ))) := by
  let J (θ : ℝ) := ∫ x in Ioi (0:ℝ), (1-Complex.exp (Complex.I*((θ*x:ℝ):ℂ))) ∂ν
  let l := comap (fun θ : ℝ => |θ|) atTop
  have hw : Tendsto (fun θ : ℝ => |θ|) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun x hx => hx.trans (le_abs_self x)⟩
  have hpos : Tendsto (fun θ : ℝ => θ) atTop l :=
    tendsto_comap_iff.mpr hw
  have hneg : Tendsto (fun θ : ℝ => -θ) atTop l :=
    tendsto_comap_iff.mpr (by simpa only [Function.comp_def,abs_neg] using hw)
  have hJ := killedLadderFourierJumpRateIsSublinearV1 (ν.restrict (Ioi 0)) hν
  change Tendsto (fun θ => J θ / (θ:ℂ)) l (𝓝 0) at hJ
  have hJu : Tendsto (fun θ : ℝ => J θ / (θ:ℂ)) atTop (𝓝 0) := hJ.comp hpos
  have hJd : Tendsto (fun θ : ℝ => J (-θ) / (θ:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_neg,div_neg,neg_neg,neg_zero] using (hJ.comp hneg).neg
  have hInv : Tendsto (fun θ : ℝ => (θ:ℂ)⁻¹) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [norm_inv,Complex.norm_real,Real.norm_eq_abs,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hw)
  have hη := hInv.const_mul (η:ℂ)
  constructor
  · have h := (hη.add (tendsto_const_nhds (x := -Complex.I*(d:ℂ)))).add hJu
    simp only [mul_zero,zero_add,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with θ ht
    have hθ : (θ:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hκ _ (by simp [Complex.mul_re])]
    have e : (∫ x in Ioi (0:ℝ), (1-Complex.exp (-(-Complex.I*(θ:ℂ))*(x:ℂ))) ∂ν)
        = J θ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      push_cast
      congr 2
      ring
    rw [e]
    field_simp [hθ]
    ring
  · have h := (hη.add (tendsto_const_nhds (x := Complex.I*(d:ℂ)))).add hJd
    simp only [mul_zero,zero_add,add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with θ ht
    have hθ : (θ:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [hκ _ (by simp [Complex.mul_re])]
    have e : (∫ x in Ioi (0:ℝ), (1-Complex.exp (-(Complex.I*(θ:ℂ))*(x:ℂ))) ∂ν)
        = J (-θ) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      push_cast
      congr 2
      ring
    rw [e]
    field_simp [hθ]
    ring
