-- Prove2me | solution 1 for Young.Hybrid.mellin_shift
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:04:16.633466+00:00
-- url     : https://prove2.me/submissions/ee8052df-1dd3-46b2-9c43-ba5fc39c80fe

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_e7.hex_c9.Thm_Young_Hybrid_contour_shift
import Theorems.hex_cf.hex_04.Thm_Young_Hybrid_differentiable_mellinW
import Theorems.hex_a7.hex_e8.Thm_Young_Hybrid_hasSum_line
import Theorems.hex_23.hex_78.Thm_Young_Hybrid_integrable_of_decay
import Theorems.hex_47.hex_4a.Thm_Young_Hybrid_norm_mellinW_le
import Mathlib

/-!
# The Mellin step of Proposition 5.3 (blueprint, stage 7)

For the smooth weight `w` (supported in `(1/4, 2)`), a Dirichlet series `Z(s) = Σ aₙ n^{-s}` with a
simple pole at `s = 1` (`Z = E/(s-1) + F` with `E`, `F` holomorphic on `Re s > 0`) and polynomial
growth on vertical lines, `mellin_shift` gives, for `X > 0` and `0 < ε < 1`,
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + it) X^{ε+it} Z(ε + it) dt`.

The ingredients are the decay `w̃(σ + it) ≪ (1 + |t|)^{-3}` (three integrations by parts,
`norm_mellinW_le`), Mellin inversion on `Re s = 2`, the interchange of sum and integral, and the
contour shift of stage 6. `mellin_shift_zCont` specialises it to `Z_{c,d}` of Lemma 5.1.
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid























































/-- Integrability from decay away from `[-1, 1]`. -/
theorem integrable_of_decay' {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ y, 1 ≤ |y| → ‖g y‖ * (1 + |y|) ^ p ≤ K) : Integrable g := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1)
    (f := fun y ↦ ‖g y‖ * (1 + |y|) ^ p) (by fun_prop)
  refine integrable_of_decay hg (K := max K B) hp fun y ↦ ?_
  by_cases hy : 1 ≤ |y|
  · exact (h y hy).trans (le_max_left _ _)
  · push Not at hy
    have := hB y ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
    exact this.trans (le_max_right _ _)

theorem rpow_le_add_rpow {X σ ε : ℝ} (hX : 0 < X) (h1 : ε ≤ σ) (h2 : σ ≤ 2) :
    X ^ σ ≤ X ^ ε + X ^ (2 : ℝ) := by
  rcases le_total 1 X with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h h2
    linarith [Real.rpow_nonneg hX.le ε]
  · have := Real.rpow_le_rpow_of_exponent_ge hX h h1
    linarith [Real.rpow_nonneg hX.le (2 : ℝ)]





end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral
open Young
open Young.Hybrid

/-- **The Mellin step of Proposition 5.3.** If `Z(s) = Σ aₙ n^{-s}` on `Re s = 2`, and
`Z = E/(s - 1) + F` on `Re s > 0` with `E`, `F` holomorphic there and `Z ≪ 1 + |Im s|` on
`ε ≤ Re s ≤ 2`, `|Im s| ≥ 1`, then
`Σ aₙ w(n/X) = w̃(1) X E(1) + (1/2π) ∫ w̃(ε + iy) X^{ε+iy} Z(ε + iy) dy`. -/
theorem solution (w : YWeight) {X ε : ℝ} (hX : 0 < X) (hε : 0 < ε) (hε1 : ε < 1)
    {a : ℕ → ℂ} {Z E F : ℂ → ℂ}
    (hsum : ∀ y : ℝ, HasSum (fun n ↦ a n * (n : ℂ) ^ (-((2 : ℝ) + y * I))) (Z ((2 : ℝ) + y * I)))
    (hnorm : Summable fun n : ℕ ↦ ‖a n‖ * (n : ℝ) ^ (-2 : ℝ))
    (hZ : ∀ s : ℂ, 0 < s.re → s ≠ 1 → Z s = (s - 1)⁻¹ * E s + F s)
    (hE : DifferentiableOn ℂ E {s | 0 < s.re}) (hF : DifferentiableOn ℂ F {s | 0 < s.re})
    (hbound : ∃ K, ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖Z s‖ ≤ K * (1 + |s.im|)) :
    HasSum (fun n ↦ a n * w.w (n / X))
      (mellinW w 1 * X * E 1 + 1 / (2 * Real.pi) *
        ∫ y : ℝ, mellinW w (ε + y * I) * (X : ℂ) ^ (ε + y * I) * Z (ε + y * I)) := by
  set U : Set ℂ := {s | 0 < s.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hXd : Differentiable ℂ fun s : ℂ ↦ (X : ℂ) ^ s :=
    fun s ↦ differentiableAt_id.const_cpow (Or.inl hX0)
  set f : ℂ → ℂ := fun s ↦ mellinW w s * (X : ℂ) ^ s * Z s with hfdef
  set h : ℂ → ℂ := fun s ↦ mellinW w s * (X : ℂ) ^ s * E s with hhdef
  set G : ℂ → ℂ := fun s ↦ mellinW w s * (X : ℂ) ^ s * F s + dslope h 1 s with hGdef
  set c : ℂ := h 1 with hcdef
  have hc : c = mellinW w 1 * X * E 1 := by simp [hcdef, hhdef]
  have hhU : DifferentiableOn ℂ h U :=
    (((differentiable_mellinW w).differentiableOn).mul hXd.differentiableOn).mul hE
  have hGU : DifferentiableOn ℂ G U :=
    ((((differentiable_mellinW w).differentiableOn).mul hXd.differentiableOn).mul hF).add
      ((differentiableOn_dslope (hU.mem_nhds (by simp [hUdef]))).2 hhU)
  set f' : ℂ → ℂ := fun s ↦ G s + c / (s - 1) with hf'def
  have hff' : ∀ s : ℂ, 0 < s.re → s ≠ 1 → f' s = f s := by
    intro s hs hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    simp only [hf'def, hGdef, hfdef, dslope_of_ne _ hs1, slope_def_field, hZ s hs hs1, hcdef,
      hhdef]
    field_simp
    ring
  -- decay of `f` on the strip
  obtain ⟨KM, hKM⟩ := norm_mellinW_le w hε
  obtain ⟨KZ, hKZ⟩ := hbound
  set C := KM * (X ^ ε + X ^ (2 : ℝ)) * max KZ 0 with hCdef
  have hfbd : ∀ s : ℂ, ε ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| → ‖f s‖ * (1 + |s.im|) ^ 2 ≤ C := by
    intro s h1 h2 h3
    have hM := hKM s h1 h2
    have hZs : ‖Z s‖ ≤ max KZ 0 * (1 + |s.im|) :=
      (hKZ s h1 h2 h3).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have hXs : ‖(X : ℂ) ^ s‖ ≤ X ^ ε + X ^ (2 : ℝ) := by
      rw [norm_cpow_eq_rpow_re_of_pos hX]; exact rpow_le_add_rpow hX h1 h2
    have hKM0 : 0 ≤ KM := le_trans (by positivity) hM
    calc ‖f s‖ * (1 + |s.im|) ^ 2
        = ‖mellinW w s‖ * ‖(X : ℂ) ^ s‖ * ‖Z s‖ * (1 + |s.im|) ^ 2 := by
          simp only [hfdef, norm_mul]
      _ ≤ ‖mellinW w s‖ * (X ^ ε + X ^ (2 : ℝ)) * (max KZ 0 * (1 + |s.im|)) *
            (1 + |s.im|) ^ 2 := by gcongr
      _ = (‖mellinW w s‖ * (1 + |s.im|) ^ 3) * (X ^ ε + X ^ (2 : ℝ)) * max KZ 0 := by ring
      _ ≤ C := by rw [hCdef]; gcongr
  have hline : ∀ σ : ℝ, ε ≤ σ → σ ≤ 2 → σ ≠ 1 → Integrable fun y : ℝ ↦ f' (σ + y * I) := by
    intro σ h1 h2 h3
    have hpath : Continuous fun y : ℝ ↦ (σ : ℂ) + y * I := by fun_prop
    have hcont : Continuous fun y : ℝ ↦ f' (σ + y * I) := by
      refine (hGU.continuousOn.comp_continuous hpath fun y ↦ ?_).add
        (continuous_const.div (hpath.sub continuous_const) fun y hy ↦ ?_)
      · show 0 < ((σ : ℂ) + y * I).re
        simp; linarith
      · have := congrArg Complex.re hy; simp at this; exact h3 (by linarith)
    refine integrable_of_decay' hcont (K := C) (p := 2) le_rfl fun y hy ↦ ?_
    have hs : ((σ : ℂ) + y * I) ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h; simp at this; rw [this] at hy; simp at hy; linarith
    rw [hff' _ (by simp; linarith) hs]
    simpa using hfbd (σ + y * I) (by simpa using h1) (by simpa using h2) (by simpa using hy)
  have hdec : ∀ δ > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ σ ∈ Icc ε 2,
      ‖f' (σ + T * I)‖ ≤ δ ∧ ‖f' (σ + ((-T : ℝ) : ℂ) * I)‖ ≤ δ := by
    intro δ hδ
    refine ⟨max 1 (C / δ), fun T hT σ hσ ↦ ?_⟩
    have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hTC : C / δ ≤ T := le_trans (le_max_right _ _) hT
    have key : ∀ τ : ℝ, |τ| = T → ‖f' (σ + τ * I)‖ ≤ δ := by
      intro τ hτ
      have hs : ((σ : ℂ) + τ * I) ≠ 1 := fun h ↦ by
        have := congrArg Complex.im h; simp at this; rw [this] at hτ; simp at hτ; linarith
      rw [hff' _ (by simp; linarith [hσ.1]) hs]
      have hb := hfbd (σ + τ * I) (by simpa using hσ.1) (by simpa using hσ.2)
        (by simpa [hτ] using hT1)
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
        zero_add, hτ] at hb
      have hpos : 0 < (1 + T) ^ 2 := by positivity
      have h1T : 1 + T ≤ (1 + T) ^ 2 := by nlinarith
      have hC0 : 0 ≤ C := le_trans (by positivity) hb
      have : ‖f (σ + τ * I)‖ ≤ C / (1 + T) ^ 2 := by rw [le_div_iff₀ hpos]; exact hb
      refine this.trans ?_
      rw [div_le_iff₀ hpos]
      have : C ≤ δ * T := by rwa [div_le_iff₀ hδ, mul_comm] at hTC
      nlinarith
    exact ⟨key T (abs_of_nonneg (by linarith)), key (-T) (by rw [abs_neg]; exact abs_of_nonneg (by linarith))⟩
  have hshift := contour_shift (f := f') (G := G) (s₀ := 1) (c := c)
    (by simpa using hε1) (by norm_num) (hGU.mono fun s hs ↦ by
      rw [mem_reProdIm] at hs; show 0 < s.re; linarith [hs.1.1])
    (fun s hs ↦ rfl) (hline ε le_rfl (by linarith) hε1.ne) (hline 2 (by linarith) le_rfl (by norm_num))
    hdec
  have heq : ∀ σ : ℝ, 0 < σ → σ ≠ 1 →
      (∫ y : ℝ, f' (σ + y * I)) = ∫ y : ℝ, mellinW w (σ + y * I) * (X : ℂ) ^ (σ + y * I) *
        Z (σ + y * I) := by
    intro σ h0 h1
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    refine hff' _ (by simpa using h0) fun h ↦ ?_
    have := congrArg Complex.re h; simp at this; exact h1 this
  rw [heq ε hε hε1.ne, heq 2 (by norm_num) (by norm_num)] at hshift
  have hL := hasSum_line w hX hsum hnorm
  convert hL using 1
  all_goals try (with_reducible_and_instances rfl)
  rw [← hc, eq_add_of_sub_eq hshift]
  generalize (∫ y : ℝ, mellinW w (ε + y * I) * (X : ℂ) ^ (ε + y * I) * Z (ε + y * I)) = J
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi) ≠ 0)
  field_simp
