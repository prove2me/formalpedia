-- Prove2me | solution 1 for Young.Hybrid.norm_phiLine_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:14:17.248154+00:00
-- url     : https://prove2.me/submissions/1e5864ea-1183-4cdf-9ce2-5d0c38e14e88

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_f1.hex_26.Thm_Young_Hybrid_line_ne_one
import Theorems.hex_f7.hex_29.Thm_Young_Hybrid_norm_eProd_le
import Theorems.hex_47.hex_4a.Thm_Young_Hybrid_norm_mellinW_le
import Theorems.hex_2f.hex_cb.Thm_Young_Hybrid_norm_riemannZeta_le
import Mathlib

/-!
# `S_{≤Y}` = residue term + shifted integral (blueprint, Prop. 5.3)

* `smoothSumSmall_split`: `S_{≤Y} = smallPart (main) + smallPart (shift)`, where `smallPart F`
  is the regrouped sum with `F r c g` in place of the evaluated moduli sum. The main term is
  the residue `w̃(1) (Q/rc) P(1) ν_c(1) δ_{kg}^{(c)}(1)`; the shift term is
  `(1/2π) ∫ w̃(ε+iy) (Q/rc)^{ε+iy} Z_{c,kg}(ε+iy) dy`.
* `integrable_phiLine`: `Φ(y) = w̃(ε+iy) ζ(ε+iy) P(ε+iy)` is integrable on `ℝ` for `0 < ε < 1`.
* `smallShift_eq`: the shift term is `(1/2π) ∫ Φ(y) H(y) dy`, where `H(y)` is a finite sum in
  which every factor other than `Φ` is bounded on the line.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid











































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

open Complex in
/-- `|Φ(y)| (1 + |y|)² ≤ K`. -/
theorem solution (w : YWeight) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ K, ∀ y : ℝ, ‖phiLine w ε y‖ * (1 + |y|) ^ 2 ≤ K := by
  obtain ⟨KM, hKM⟩ := norm_mellinW_le w hε
  obtain ⟨C, hC⟩ := norm_eProd_le hε
  set Z := (1 - ε)⁻¹ + 1 + 1 / ε
  refine ⟨KM * Z * max C 0, fun y ↦ ?_⟩
  set s : ℂ := ε + y * I
  have hsre : s.re = ε := by simp [s]
  have hsim : s.im = y := by simp [s]
  have hM := hKM s (by rw [hsre]) (by rw [hsre]; linarith)
  rw [hsim] at hM
  have hE : ‖eProd s‖ ≤ max C 0 := (hC s (by rw [hsre])).trans (le_max_left _ _)
  have hζ : ‖riemannZeta s‖ ≤ Z * (1 + |y|) := by
    have h := norm_riemannZeta_le hε (s := s) (by rw [hsre]) (line_ne_one hε1 y)
    have h1 : 1 - ε ≤ ‖s - 1‖ := by
      have := abs_re_le_norm (s - 1)
      rw [sub_re, hsre, one_re, abs_of_neg (by linarith)] at this
      linarith
    have h2 : ‖s - 1‖⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ (by linarith) h1
    have h3 : ‖s‖ ≤ 1 + |y| := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [hsre, hsim, abs_of_pos hε] at this; linarith
    have hy : 0 ≤ |y| := abs_nonneg y
    have hZ1 : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith)
    calc ‖riemannZeta s‖ ≤ ‖s - 1‖⁻¹ + 1 + ‖s‖ / ε := h
      _ ≤ (1 - ε)⁻¹ + 1 + (1 + |y|) / ε := by gcongr
      _ ≤ Z * (1 + |y|) := by
          simp only [Z]
          rw [add_mul, add_mul, div_eq_mul_inv, one_div]
          nlinarith [mul_nonneg hZ1 hy, inv_nonneg.2 hε.le]
  have hKM0 : 0 ≤ KM := le_trans (by positivity) hM
  calc ‖phiLine w ε y‖ * (1 + |y|) ^ 2
      = ‖mellinW w s‖ * ‖riemannZeta s‖ * ‖eProd s‖ * (1 + |y|) ^ 2 := by
        simp only [phiLine, norm_mul, s]
    _ ≤ ‖mellinW w s‖ * (Z * (1 + |y|)) * max C 0 * (1 + |y|) ^ 2 := by gcongr
    _ = (‖mellinW w s‖ * (1 + |y|) ^ 3) * Z * max C 0 := by ring
    _ ≤ KM * Z * max C 0 := by gcongr
