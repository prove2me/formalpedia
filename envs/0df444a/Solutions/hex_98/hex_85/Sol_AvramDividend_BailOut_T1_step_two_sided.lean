-- Prove2me | solution 1 for AvramDividend.BailOut.T1.step_two_sided
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:18:20.85716+00:00
-- url     : https://prove2.me/submissions/0d59a299-d5ba-4341-ae73-ee93287dae4b

import Theorems.hex_62.hex_0d.Thm_AvramDividend_BailOut_classical_bridge
import Theorems.hex_ec.hex_bf.Thm_AvramDividend_Classical_avram_ja18_standing_X_integrable_fixedtime
import Definitions.hex_4f.hex_55.Def_BailOutVFIface


/-!
# VF module Step: one-step bound for `g = affine + exponential sum`

Generalizes the sibling mission's `AD3.step_bound` from exponential sums to
`g(y) = α y + β + ∑ a_k e^{k y}`. With `m = E[X_1]` (`psiDerivZero`), `(Γ - q) g(y) =
expSumL a y + α m - q(α y + β)`. Proof: `F(u) = ∑ a_k e^{kz} e^{u(ψ_k - q)} + e^{-qu}(α(z+um)+β)`
has `F(h) = e^{-qh} E[g(z + X_h)]`, `F(0) = g(z)` and `F'(u) = e^{-qu} E[(Γ-q)g(z + X_u)]`, which is
bounded via a pointwise bound and `E X_u = u m`; mean value theorem; the linear-extension tail is
bounded by a Chernoff estimate.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

set_option linter.unusedSectionVars false

namespace AvramDividend.BailOut.VF.StepAux

open AvramDividend.BailOut AvramDividend.BailOut.VF

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma Xm (Lv : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) : Measurable (Lv.X t) :=
  (Lv.adapted t).mono (𝓕.le t) le_rfl

lemma lap (Lv : SpectrallyNegativeLevy P 𝓕) (t : ℝ≥0) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp (θ * Lv.X t ω)) P ∧
      ∫ ω, Real.exp (θ * Lv.X t ω) ∂P = Real.exp (t * Lv.triplet.laplaceExponent θ) := by
  have h := Lv.laplace t θ hθ
  refine ⟨?_, h⟩
  by_contra hni
  rw [integral_undef hni] at h
  exact (Real.exp_pos _).ne' h.symm

lemma incr_ident (Lv : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) :
    IdentDistrib (fun ω => Lv.X t ω - Lv.X s ω) (Lv.X (t - s)) P P :=
  ⟨((Xm Lv t).sub (Xm Lv s)).aemeasurable, (Xm Lv (t - s)).aemeasurable,
    Lv.stationary_increments s t hst⟩

lemma incr_exp (Lv : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    Integrable (fun ω => Real.exp (θ * (Lv.X t ω - Lv.X s ω))) P ∧
      ∫ ω, Real.exp (θ * (Lv.X t ω - Lv.X s ω)) ∂P =
        Real.exp (((t : ℝ) - s) * Lv.triplet.laplaceExponent θ) := by
  have hid : IdentDistrib (fun ω => Real.exp (θ * (Lv.X t ω - Lv.X s ω)))
      (fun ω => Real.exp (θ * Lv.X (t - s) ω)) P P :=
    (incr_ident Lv hst).comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hl := lap Lv (t - s) hθ
  rw [NNReal.coe_sub hst] at hl
  exact ⟨hid.integrable_iff.mpr hl.1, hid.integral_eq.trans hl.2⟩

lemma incr_sq (Lv : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    Integrable (fun ω => (Real.exp (θ * (Lv.X t ω - Lv.X s ω)) - 1) ^ 2) P ∧
      ∫ ω, (Real.exp (θ * (Lv.X t ω - Lv.X s ω)) - 1) ^ 2 ∂P =
        Real.exp (((t : ℝ) - s) * Lv.triplet.laplaceExponent (2 * θ)) -
          2 * Real.exp (((t : ℝ) - s) * Lv.triplet.laplaceExponent θ) + 1 := by
  have key : ∀ y : ℝ, (Real.exp (θ * y) - 1) ^ 2 =
      Real.exp ((2 * θ) * y) - 2 * Real.exp (θ * y) + 1 := by
    intro y
    have : Real.exp ((2 * θ) * y) = Real.exp (θ * y) * Real.exp (θ * y) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  have h1 := incr_exp Lv hst hθ
  have h2 := incr_exp Lv hst (show 0 ≤ 2 * θ by linarith)
  have hfun : (fun ω => (Real.exp (θ * (Lv.X t ω - Lv.X s ω)) - 1) ^ 2) =
      fun ω => Real.exp ((2 * θ) * (Lv.X t ω - Lv.X s ω)) -
        2 * Real.exp (θ * (Lv.X t ω - Lv.X s ω)) + 1 := by
    funext ω; exact key _
  have hi2 : Integrable (fun ω => Real.exp ((2 * θ) * (Lv.X t ω - Lv.X s ω)) -
        2 * Real.exp (θ * (Lv.X t ω - Lv.X s ω))) P := h2.1.sub (h1.1.const_mul 2)
  rw [hfun]
  refine ⟨hi2.add (integrable_const 1), ?_⟩
  rw [integral_add hi2 (integrable_const 1),
    integral_sub h2.1 (h1.1.const_mul 2), integral_const_mul, h1.2, h2.2]
  simp

lemma pw (Lv : SpectrallyNegativeLevy P 𝓕) (u : ℝ≥0) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun ω => Real.exp (k * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) P ∧
      ∫ ω, Real.exp (k * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2 ∂P =
        Real.exp ((u : ℝ) * Lv.triplet.laplaceExponent (k + 2)) -
          2 * Real.exp ((u : ℝ) * Lv.triplet.laplaceExponent (k + 1)) +
          Real.exp ((u : ℝ) * Lv.triplet.laplaceExponent k) := by
  have key : ∀ y : ℝ, Real.exp (k * y) * (Real.exp y - 1) ^ 2 =
      Real.exp ((k + 2) * y) - 2 * Real.exp ((k + 1) * y) + Real.exp (k * y) := by
    intro y
    rw [show (k + 2) * y = k * y + y + y by ring, show (k + 1) * y = k * y + y by ring]
    simp only [Real.exp_add]
    ring
  have h0 := lap Lv u hk
  have h1 := lap Lv u (show 0 ≤ k + 1 by linarith)
  have h2 := lap Lv u (show 0 ≤ k + 2 by linarith)
  have hfun : (fun ω => Real.exp (k * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) =
      fun ω => Real.exp ((k + 2) * Lv.X u ω) - 2 * Real.exp ((k + 1) * Lv.X u ω) +
        Real.exp (k * Lv.X u ω) := by
    funext ω; exact key _
  have hi2 : Integrable (fun ω => Real.exp ((k + 2) * Lv.X u ω) -
        2 * Real.exp ((k + 1) * Lv.X u ω)) P := h2.1.sub (h1.1.const_mul 2)
  rw [hfun]
  refine ⟨hi2.add h0.1, ?_⟩
  rw [integral_add hi2 h0.1,
    integral_sub h2.1 (h1.1.const_mul 2), integral_const_mul, h0.2, h1.2, h2.2]

lemma psi_bound (Lv : SpectrallyNegativeLevy P 𝓕) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ : ℝ, 0 ≤ θ → Lv.triplet.laplaceExponent θ ≤ K * (1 + θ ^ 2) := by
  set T := Lv.triplet
  have hint : Integrable (fun y : ℝ => min 1 (y ^ 2)) T.ν := by
    refine ⟨(by fun_prop : Continuous fun y : ℝ => min 1 (y ^ 2)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => le_min zero_le_one (sq_nonneg y))]
    exact T.ν_levy
  set M : ℝ := ∫ y, min 1 (y ^ 2) ∂T.ν with hMdef
  have hM : 0 ≤ M := integral_nonneg fun y => le_min zero_le_one (sq_nonneg y)
  refine ⟨|T.c| + T.σ ^ 2 / 2 + M, by positivity, fun θ hθ => ?_⟩
  have hneg : ∀ᵐ y ∂T.ν, y < 0 := by
    rw [ae_iff]
    have : {a : ℝ | ¬ a < 0} = Ici 0 := by ext; simp
    rw [this]; exact T.ν_nonneg_support
  have hb : ∀ᵐ y ∂T.ν,
      Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0) ≤ θ ^ 2 * min 1 (y ^ 2) := by
    filter_upwards [hneg] with y hy
    have hx : θ * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ hy.le
    have hexp1 : Real.exp (θ * y) ≤ 1 := Real.exp_le_one_iff.mpr hx
    by_cases h1 : |y| < 1
    · rw [if_pos h1]
      have hy2 : y ^ 2 ≤ 1 := by
        have := abs_lt.mp h1; nlinarith
      rw [min_eq_right hy2]
      have : Real.exp (θ * y) - 1 - θ * y ≤ (θ * y) ^ 2 := by
        by_cases hs : |θ * y| ≤ 1
        · exact (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hs)).2
        · push Not at hs
          rw [abs_of_nonpos hx] at hs
          nlinarith
      calc _ ≤ (θ * y) ^ 2 := this
        _ = θ ^ 2 * y ^ 2 := by ring
    · rw [if_neg h1, sub_zero]
      have : 0 ≤ θ ^ 2 * min 1 (y ^ 2) :=
        mul_nonneg (sq_nonneg θ) (le_min zero_le_one (sq_nonneg y))
      linarith
  have hI : ∫ y, (Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) ∂T.ν ≤ θ ^ 2 * M := by
    calc _ ≤ ∫ y, θ ^ 2 * min 1 (y ^ 2) ∂T.ν := by
          by_cases hfi : Integrable (fun y =>
              Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) T.ν
          · exact integral_mono_ae hfi (hint.const_mul _) hb
          · rw [integral_undef hfi]
            exact integral_nonneg fun y =>
              mul_nonneg (sq_nonneg θ) (le_min zero_le_one (sq_nonneg y))
      _ = θ ^ 2 * M := integral_const_mul _ _
  have hψ : T.laplaceExponent θ = T.c * θ + T.σ ^ 2 * θ ^ 2 / 2 +
      ∫ y, (Real.exp (θ * y) - 1 - (if |y| < 1 then θ * y else 0)) ∂T.ν := rfl
  rw [hψ]
  have h1 : T.c * θ ≤ |T.c| * (1 + θ ^ 2) := by
    have : θ ≤ 1 + θ ^ 2 := by nlinarith [sq_nonneg (θ - 1)]
    calc T.c * θ ≤ |T.c| * θ := mul_le_mul_of_nonneg_right (le_abs_self _) hθ
      _ ≤ |T.c| * (1 + θ ^ 2) := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  nlinarith [sq_nonneg T.σ, sq_nonneg θ, mul_nonneg hM (sq_nonneg θ)]

/-- independence factorization at time `s` for `𝓕_s`-measurable weights -/
lemma factor (Lv : SpectrallyNegativeLevy P 𝓕) {s t : ℝ≥0} (hst : s ≤ t) (W : Ω → ℝ)
    (hW : Measurable[𝓕 s] W) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫ ω, W ω * φ (Lv.X t ω - Lv.X s ω) ∂P =
      (∫ ω, W ω ∂P) * ∫ ω, φ (Lv.X t ω - Lv.X s ω) ∂P := by
  have hind := (Lv.indep_increments s t hst).symm
  have hYc : MeasurableSpace.comap (fun ω => φ (Lv.X t ω - Lv.X s ω)) inferInstance ≤
      MeasurableSpace.comap (fun ω => Lv.X t ω - Lv.X s ω) inferInstance := by
    have : (fun ω => φ (Lv.X t ω - Lv.X s ω)) = φ ∘ (fun ω => Lv.X t ω - Lv.X s ω) := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hφ.comap_le
  have hiF : IndepFun W (fun ω => φ (Lv.X t ω - Lv.X s ω)) P :=
    (IndepFun_iff_Indep _ _ P).mpr
      (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind hW.comap_le) hYc)
  exact hiF.integral_mul_eq_mul_integral ((hW.mono (𝓕.le s) le_rfl).aestronglyMeasurable)
    ((hφ.comp ((Xm Lv t).sub (Xm Lv s))).aestronglyMeasurable)

lemma intX (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) (u : ℝ≥0) :
    Integrable (Lv.X u) P := by
  obtain ⟨L, -, -, -, hae, -, -, -, hSt, -, -, -, -⟩ := AvramDividend.BailOut.classical_bridge Lv
  exact (AvramDividend.Classical.avram_ja18_standing_X_integrable_fixedtime L (hSt hL) u).congr
    (hae.mono fun ω h => h u)

lemma mean_add (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) (s t : ℝ≥0) :
    ∫ ω, Lv.X (s + t) ω ∂P = ∫ ω, Lv.X s ω ∂P + ∫ ω, Lv.X t ω ∂P := by
  have hst : s ≤ s + t := le_add_of_nonneg_right bot_le
  have hid := incr_ident Lv hst
  rw [add_tsub_cancel_left] at hid
  have hiI : Integrable (fun ω => Lv.X (s + t) ω - Lv.X s ω) P :=
    hid.integrable_iff.mpr (intX Lv hL t)
  have heq : (fun ω => Lv.X (s + t) ω) = fun ω => Lv.X s ω + (Lv.X (s + t) ω - Lv.X s ω) := by
    funext ω; ring
  rw [heq, integral_add (intX Lv hL s) hiI, hid.integral_eq]

lemma mean_lin (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions) (u : ℝ≥0) :
    ∫ ω, Lv.X u ω ∂P = (u : ℝ) * Lv.psiDerivZero := by
  set f : ℝ≥0 → ℝ := fun u => ∫ ω, Lv.X u ω ∂P with hf
  have hm : Lv.psiDerivZero = f 1 := rfl
  set g : ℝ≥0 → ℝ := fun u => f u - (u : ℝ) * f 1 with hg
  have gadd : ∀ s t, g (s + t) = g s + g t := by
    intro s t; simp only [hg, hf]; rw [mean_add Lv hL s t]; push_cast; ring
  have g0 : g 0 = 0 := by
    simp only [hg, hf, Lv.X_zero]; simp
  have gnat : ∀ n : ℕ, g (n : ℝ≥0) = 0 := by
    intro n; induction n with
    | zero => simpa using g0
    | succ k ih =>
      rw [Nat.cast_succ, gadd, ih]; simp [hg]
  have gmul : ∀ (n : ℕ) (v : ℝ≥0), g ((n : ℝ≥0) * v) = n * g v := by
    intro n v; induction n with
    | zero => simpa using g0
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, gadd, ih]; push_cast; ring
  -- upper bound on `[0,1]`
  set B : ℝ := Real.exp |Lv.triplet.laplaceExponent 1| + |f 1| with hB
  have gub : ∀ v : ℝ≥0, v ≤ 1 → g v ≤ B := by
    intro v hv
    have h1 := lap Lv v (show (0:ℝ) ≤ 1 by norm_num)
    simp only [one_mul] at h1
    have hfv : f v ≤ Real.exp ((v : ℝ) * Lv.triplet.laplaceExponent 1) := by
      rw [← h1.2]
      exact integral_mono (intX Lv hL v) h1.1 fun ω => by
        have := Real.add_one_le_exp (Lv.X v ω); simp only; linarith
    have hv' : (v : ℝ) ≤ 1 := by exact_mod_cast hv
    have hv0 : (0 : ℝ) ≤ v := v.coe_nonneg
    have he : Real.exp ((v : ℝ) * Lv.triplet.laplaceExponent 1) ≤
        Real.exp |Lv.triplet.laplaceExponent 1| := by
      apply Real.exp_le_exp.mpr
      calc (v : ℝ) * Lv.triplet.laplaceExponent 1 ≤ (v : ℝ) * |Lv.triplet.laplaceExponent 1| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hv0
        _ ≤ 1 * |Lv.triplet.laplaceExponent 1| := mul_le_mul_of_nonneg_right hv' (abs_nonneg _)
        _ = _ := one_mul _
    have : -((v : ℝ) * f 1) ≤ |f 1| := by
      calc -((v : ℝ) * f 1) ≤ |(v : ℝ) * f 1| := neg_le_abs _
        _ = (v : ℝ) * |f 1| := by rw [abs_mul, abs_of_nonneg hv0]
        _ ≤ 1 * |f 1| := mul_le_mul_of_nonneg_right hv' (abs_nonneg _)
        _ = |f 1| := one_mul _
    simp only [hg]; linarith
  have gle : ∀ v : ℝ≥0, g v ≤ 0 := by
    intro v
    by_contra hpos
    push Not at hpos
    obtain ⟨n, hn⟩ := exists_nat_gt (B / g v)
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        have hB0 : 0 ≤ B := by positivity
        have := div_nonneg hB0 hpos.le
        simp at hn; linarith
      · exact h
    set w : ℝ≥0 := (n : ℝ≥0) * v
    have hfl : (⌊w⌋₊ : ℝ≥0) ≤ w := Nat.floor_le bot_le
    have hsplit : w = (⌊w⌋₊ : ℝ≥0) + (w - ⌊w⌋₊) := (add_tsub_cancel_of_le hfl).symm
    have hfrac : w - ⌊w⌋₊ ≤ 1 := by
      have := Nat.lt_floor_add_one w
      rw [tsub_le_iff_left]; exact this.le
    have h1 : (n : ℝ) * g v = g (w - ⌊w⌋₊) := by
      rw [← gmul, show (n : ℝ≥0) * v = w from rfl]
      conv_lhs => rw [hsplit]
      rw [gadd, gnat, zero_add]
    have h2 := gub _ hfrac
    rw [← h1] at h2
    rw [div_lt_iff₀ hpos] at hn
    linarith
  have gge : ∀ v : ℝ≥0, 0 ≤ g v := by
    intro v
    have hc : v ≤ (⌈v⌉₊ : ℝ≥0) := Nat.le_ceil v
    have := gadd v (⌈v⌉₊ - v)
    rw [add_tsub_cancel_of_le hc, gnat] at this
    have := gle (⌈v⌉₊ - v)
    linarith
  have := le_antisymm (gle u) (gge u)
  simp only [hg] at this
  rw [hm]; simp only [hf] at this ⊢; linarith

lemma amgm (a δ : ℝ) (hδ : 0 < δ) : 2 * |a| ≤ a ^ 2 / δ + δ := by
  have h : 2 * δ * |a| ≤ a ^ 2 + δ ^ 2 := by
    nlinarith [sq_nonneg (|a| - δ), sq_abs a, abs_nonneg a]
  have : a ^ 2 / δ + δ = (a ^ 2 + δ ^ 2) / δ := by field_simp
  rw [this, le_div_iff₀ hδ]
  linarith

lemma absx (x δ : ℝ) (hδ : 0 < δ) : |x| ≤ (Real.exp x - 1) ^ 2 / δ + δ - x := by
  have h0 : 0 ≤ (Real.exp x - 1) ^ 2 / δ + δ := by positivity
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have h1 := amgm (Real.exp x - 1) δ hδ
    have h2 : x ≤ Real.exp x - 1 := by linarith [Real.add_one_le_exp x]
    have h3 : |Real.exp x - 1| = Real.exp x - 1 := abs_of_nonneg (by linarith)
    rw [h3] at h1
    linarith
  · rw [abs_of_neg hx]; linarith

lemma gap {r₁ x : ℝ} (hr : 0 < r₁) (hx : r₁ < |x|) :
    (1 - Real.exp (-r₁)) ^ 2 ≤ (Real.exp x - 1) ^ 2 := by
  have h2 : -r₁ + 1 ≤ Real.exp (-r₁) := Real.add_one_le_exp _
  have h4 : Real.exp (-r₁) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hd : 0 ≤ 1 - Real.exp (-r₁) := by linarith
  have key : 1 - Real.exp (-r₁) ≤ |Real.exp x - 1| := by
    rcases lt_abs.mp hx with h | h
    · have h1 : r₁ + 1 ≤ Real.exp r₁ := Real.add_one_le_exp r₁
      have h3 : Real.exp r₁ < Real.exp x := Real.exp_lt_exp.mpr h
      rw [abs_of_pos (by linarith)]
      linarith
    · have h3 : Real.exp x < Real.exp (-r₁) := Real.exp_lt_exp.mpr (by linarith)
      rw [abs_of_neg (by linarith)]
      linarith
  calc (1 - Real.exp (-r₁)) ^ 2 ≤ |Real.exp x - 1| ^ 2 := pow_le_pow_left₀ hd key 2
    _ = (Real.exp x - 1) ^ 2 := sq_abs _

/-- pointwise bound on `(Γ - q) g (z + x)` -/
lemma P1 (T : LevyTriplet) {q C ε r r₁ c₁ m α β δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr₁r : r₁ ≤ r) (hr₁1 : r₁ ≤ 1) (hc₁ : 0 ≤ c₁)
    (hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2)
    {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r → expSumL T q a y + α * m - q * (α * y + β) ≤ ε)
    {z : ℝ} (hz0 : 0 ≤ z) (hzC : z ≤ C) (x : ℝ) :
    expSumL T q a (z + x) + α * m - q * (α * (z + x) + β) ≤
      ε + c₁ * (((∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
          Real.exp (((k : ℕ) : ℝ) * (C + 1))) + (|α * m| + |q * β| + |q * α| * C)) *
          (Real.exp (0 * x) * (Real.exp x - 1) ^ 2) +
        ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
          Real.exp (((k : ℕ) : ℝ) * C) *
          (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2)) +
      |q * α| * ((Real.exp (0 * x) * (Real.exp x - 1) ^ 2) / δ + δ - x) := by
  set K₀ := ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  set K₂ := |α * m| + |q * β| + |q * α| * C with hK₂
  set S := ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * C) *
    (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2) with hS
  have hC0 : 0 ≤ C := le_trans hz0 hzC
  have hK0 : 0 ≤ K₀ :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hK2 : 0 ≤ K₂ := by positivity
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have he0 : Real.exp (0 * x) = 1 := by simp
  rw [he0, one_mul]
  have hP : 0 ≤ (K₀ + K₂) * (Real.exp x - 1) ^ 2 := mul_nonneg (add_nonneg hK0 hK2) (sq_nonneg _)
  have hax := absx x δ hδ
  have hlin : -(q * α * x) ≤ |q * α| * ((Real.exp x - 1) ^ 2 / δ + δ - x) := by
    calc -(q * α * x) ≤ |q * α * x| := neg_le_abs _
      _ = |q * α| * |x| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hax (abs_nonneg _)
  have hlin0 : 0 ≤ |q * α| * ((Real.exp x - 1) ^ 2 / δ + δ - x) :=
    mul_nonneg (abs_nonneg _) ((abs_nonneg x).trans hax)
  have hconst : α * m - q * β - q * α * z ≤ K₂ := by
    have h1 : α * m ≤ |α * m| := le_abs_self _
    have h2 : -(q * β) ≤ |q * β| := neg_le_abs _
    have h3 : -(q * α * z) ≤ |q * α| * C := by
      calc -(q * α * z) ≤ |q * α * z| := neg_le_abs _
        _ = |q * α| * z := by rw [abs_mul, abs_of_nonneg hz0]
        _ ≤ |q * α| * C := mul_le_mul_of_nonneg_left hzC (abs_nonneg _)
    simp only [hK₂]; linarith
  have habs : ∀ y, expSumL T q a y ≤ ∑ k : Fin (N + 1),
      |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * y) := by
    intro y; unfold expSumL
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hexpand : expSumL T q a (z + x) + α * m - q * (α * (z + x) + β) =
      expSumL T q a (z + x) + (α * m - q * β - q * α * z) - q * α * x := by ring
  by_cases hx : |x| ≤ r₁
  · obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    have hy := hgen (z + x) (by linarith) (by linarith)
    have : 0 ≤ c₁ * ((K₀ + K₂) * (Real.exp x - 1) ^ 2 + S) := mul_nonneg hc₁ (add_nonneg hP hS0)
    linarith
  · push Not at hx
    have hg := hgap x hx
    have hK2' : K₂ ≤ c₁ * (K₂ * (Real.exp x - 1) ^ 2) := by
      calc K₂ = K₂ * 1 := (mul_one _).symm
        _ ≤ K₂ * (c₁ * (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_left hg hK2
        _ = _ := by ring
    have hE : expSumL T q a (z + x) ≤ c₁ * (K₀ * (Real.exp x - 1) ^ 2) + c₁ * S := by
      by_cases hx1 : x ≤ 1
      · have h1 : expSumL T q a (z + x) ≤ K₀ := (habs _).trans (Finset.sum_le_sum fun k _ =>
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))) (abs_nonneg _))
        have h2 : K₀ ≤ c₁ * (K₀ * (Real.exp x - 1) ^ 2) := by
          calc K₀ = K₀ * 1 := (mul_one _).symm
            _ ≤ K₀ * (c₁ * (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_left hg hK0
            _ = c₁ * (K₀ * (Real.exp x - 1) ^ 2) := by ring
        have h3 : 0 ≤ c₁ * S := mul_nonneg hc₁ hS0
        linarith
      · push Not at hx1
        have h1 : expSumL T q a (z + x) ≤ c₁ * S := by
          refine (habs _).trans ?_
          rw [hS, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          have hk : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
          have e1 : Real.exp (((k : ℕ) : ℝ) * (z + x)) ≤
              Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
          calc |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * (z + x))
              ≤ |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
                  (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) :=
                mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
            _ = |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
                  (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) * 1 :=
                (mul_one _).symm
            _ ≤ |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
                  (Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (((k : ℕ) : ℝ) * x)) *
                  (c₁ * (Real.exp x - 1) ^ 2) := mul_le_mul_of_nonneg_left hg (by positivity)
            _ = c₁ * (|a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
                  Real.exp (((k : ℕ) : ℝ) * C) *
                  (Real.exp (((k : ℕ) : ℝ) * x) * (Real.exp x - 1) ^ 2)) := by ring
        have := mul_nonneg hc₁ (mul_nonneg hK0 (sq_nonneg (Real.exp x - 1)))
        linarith
    rw [hexpand]
    have : c₁ * ((K₀ + K₂) * (Real.exp x - 1) ^ 2 + S) =
        c₁ * (K₀ * (Real.exp x - 1) ^ 2) + c₁ * S + c₁ * (K₂ * (Real.exp x - 1) ^ 2) := by ring
    linarith

noncomputable def stpQ (T : LevyTriplet) (k u : ℝ) : ℝ :=
  Real.exp (u * T.laplaceExponent (k + 2)) - 2 * Real.exp (u * T.laplaceExponent (k + 1)) +
    Real.exp (u * T.laplaceExponent k)


lemma bddInt {f : Ω → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ ω, |f ω| ≤ B) :
    Integrable f P :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb ω)

/-- expectation bound on `(Γ - q) g (z + X_u)` -/
lemma M (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q C ε r r₁ c₁ α β δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hr₁r : r₁ ≤ r) (hr₁1 : r₁ ≤ 1) (hc₁ : 0 ≤ c₁)
    (hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2)
    {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β) ≤ ε)
    {z : ℝ} (hz0 : 0 ≤ z) (hzC : z ≤ C) (u : ℝ≥0) :
    ∑ k : Fin (N + 1), a k * (Lv.triplet.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp ((u : ℝ) * Lv.triplet.laplaceExponent ((k : ℕ) : ℝ)) +
      α * Lv.psiDerivZero - q * (α * (z + (u : ℝ) * Lv.psiDerivZero) + β) ≤
      ε + (c₁ * (((∑ k : Fin (N + 1), |a k * (Lv.triplet.laplaceExponent ((k : ℕ) : ℝ) - q)| *
          Real.exp (((k : ℕ) : ℝ) * (C + 1))) +
          (|α * Lv.psiDerivZero| + |q * β| + |q * α| * C)) * stpQ Lv.triplet 0 u +
        ∑ k : Fin (N + 1), |a k * (Lv.triplet.laplaceExponent ((k : ℕ) : ℝ) - q)| *
          Real.exp (((k : ℕ) : ℝ) * C) * stpQ Lv.triplet ((k : ℕ) : ℝ) u) +
      |q * α| * (stpQ Lv.triplet 0 u / δ + δ - (u : ℝ) * Lv.psiDerivZero)) := by
  set T := Lv.triplet with hT
  set m := Lv.psiDerivZero with hm
  set K₀ := ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  set K₂ := |α * m| + |q * β| + |q * α| * C with hK₂
  have hc : ∀ c : ℝ, ∫ _ : Ω, c ∂P = c := fun c => by simp
  have hlhs_int : ∀ k : Fin (N + 1), Integrable (fun ω => a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (((k : ℕ) : ℝ) * Lv.X u ω)) P :=
    fun k => (lap Lv u (Nat.cast_nonneg _)).1.const_mul _
  have hfun : (fun ω => expSumL T q a (z + Lv.X u ω)) = fun ω => ∑ k : Fin (N + 1),
      a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) := by
    funext ω; unfold expSumL
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, Real.exp_add]; ring
  have hLint : Integrable (fun ω => expSumL T q a (z + Lv.X u ω)) P := by
    rw [hfun]; exact integrable_finsetSum _ fun k _ => hlhs_int k
  have hL1 : ∫ ω, expSumL T q a (z + Lv.X u ω) ∂P =
      ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) * Real.exp ((u : ℝ) * T.laplaceExponent ((k : ℕ) : ℝ)) := by
    rw [hfun, integral_finsetSum _ (fun k _ => hlhs_int k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (lap Lv u (Nat.cast_nonneg _)).2]
  have hXi := intX Lv hL u
  have hmean : ∫ ω, Lv.X u ω ∂P = (u : ℝ) * m := mean_lin Lv hL u
  have hLHSfun : (fun ω => expSumL T q a (z + Lv.X u ω) + α * m - q * (α * (z + Lv.X u ω) + β)) =
      fun ω => expSumL T q a (z + Lv.X u ω) +
        ((α * m - q * (α * z + β)) + (-(q * α)) * Lv.X u ω) := by
    funext ω; ring
  have h2i : Integrable (fun ω => (α * m - q * (α * z + β)) + (-(q * α)) * Lv.X u ω) P :=
    (integrable_const _).add (hXi.const_mul _)
  have hLHSint : Integrable
      (fun ω => expSumL T q a (z + Lv.X u ω) + α * m - q * (α * (z + Lv.X u ω) + β)) P := by
    rw [hLHSfun]; exact hLint.add h2i
  have hLHS : ∫ ω, (expSumL T q a (z + Lv.X u ω) + α * m - q * (α * (z + Lv.X u ω) + β)) ∂P =
      ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) * Real.exp ((u : ℝ) * T.laplaceExponent ((k : ℕ) : ℝ)) +
      α * m - q * (α * (z + (u : ℝ) * m) + β) := by
    rw [hLHSfun, integral_add hLint h2i, integral_add (integrable_const _) (hXi.const_mul _),
      integral_const_mul, hmean, hL1, hc]
    ring
  have hpw0 := pw Lv u (le_refl (0 : ℝ))
  have hpwk : ∀ k : Fin (N + 1), _ := fun k => pw Lv u (Nat.cast_nonneg (α := ℝ) (k : ℕ))
  have hSint : Integrable (fun ω => ∑ k : Fin (N + 1),
      |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) P :=
    integrable_finsetSum _ fun k _ => (hpwk k).1.const_mul _
  have hSeq : ∫ ω, (∑ k : Fin (N + 1),
      |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| * Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) ∂P =
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) * stpQ T ((k : ℕ) : ℝ) u := by
    rw [integral_finsetSum _ (fun k _ => (hpwk k).1.const_mul _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, (hpwk k).2]; rfl
  have hQ0 : ∫ ω, Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2 ∂P = stpQ T 0 u :=
    hpw0.2
  have hI4 : Integrable (fun ω => (K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) P := hpw0.1.const_mul _
  have hA : Integrable (fun ω => (K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) P := hI4.add hSint
  have hI6 : Integrable (fun ω =>
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ) P := hpw0.1.div_const δ
  have hI5 : Integrable (fun ω =>
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ) P :=
    hI6.add (integrable_const δ)
  have hB : Integrable (fun ω =>
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ - Lv.X u ω) P :=
    hI5.sub hXi
  have hI3 : Integrable (fun ω => c₁ * ((K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2))) P :=
    hA.const_mul c₁
  have hI1 : Integrable (fun ω => ε + c₁ * ((K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2))) P :=
    (integrable_const ε).add hI3
  have hI2 : Integrable (fun ω => |q * α| *
      ((Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ - Lv.X u ω)) P :=
    hB.const_mul _
  have hRint : Integrable (fun ω => ε + c₁ * ((K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) +
      |q * α| * ((Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ -
        Lv.X u ω)) P :=
    hI1.add hI2
  calc _ = ∫ ω, (expSumL T q a (z + Lv.X u ω) + α * m - q * (α * (z + Lv.X u ω) + β)) ∂P :=
        hLHS.symm
    _ ≤ ∫ ω, (ε + c₁ * ((K₀ + K₂) *
      (Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) +
      ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
        Real.exp (((k : ℕ) : ℝ) * C) *
        (Real.exp (((k : ℕ) : ℝ) * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2)) +
      |q * α| * ((Real.exp (0 * Lv.X u ω) * (Real.exp (Lv.X u ω) - 1) ^ 2) / δ + δ -
        Lv.X u ω)) ∂P :=
        integral_mono hLHSint hRint fun ω =>
          P1 T hε hδ hr₁r hr₁1 hc₁ hgap a hgen hz0 hzC (Lv.X u ω)
    _ = _ := by
        rw [integral_add hI1 hI2, integral_add (integrable_const ε) hI3, integral_const_mul,
          integral_const_mul, integral_add hI4 hSint, integral_const_mul,
          integral_sub hI5 hXi, integral_add hI6 (integrable_const δ), integral_div, hQ0, hSeq,
          hmean, hc, hc]
        ring

/-- `E[g(z + X_h)] = Phi z` for `g = affExp α β a` -/
noncomputable def Phi (T : LevyTriplet) (α β m h : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (z : ℝ) : ℝ :=
  (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
    Real.exp (h * T.laplaceExponent ((k : ℕ) : ℝ))) + (α * (z + h * m) + β)

lemma MV (T : LevyTriplet) {q ε h₁ α β m : ℝ} (hq : 0 < q) (hε : 0 < ε)
    {N : ℕ} (a : Fin (N + 1) → ℝ) (δ : ℝ → ℝ) {z : ℝ}
    (hM : ∀ u : ℝ, 0 ≤ u → ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (u * T.laplaceExponent ((k : ℕ) : ℝ)) +
      α * m - q * (α * (z + u * m) + β) ≤ ε + δ u)
    (hδ : ∀ u : ℝ, 0 < u → u < h₁ → |δ u| ≤ ε / 2) {h : ℝ} (hh : 0 < h) (hh1 : h < h₁) :
    Real.exp (-(q * h)) * Phi T α β m h a z - affExp α β a z ≤ h * (3 / 2 * ε) := by
  set F : ℝ → ℝ := fun u => (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
    Real.exp (u * (T.laplaceExponent ((k : ℕ) : ℝ) - q))) +
      Real.exp (-(q * u)) * (α * (z + u * m) + β) with hF
  set F' : ℝ → ℝ := fun u => (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
    (Real.exp (u * (T.laplaceExponent ((k : ℕ) : ℝ) - q)) * (T.laplaceExponent ((k : ℕ) : ℝ) - q))) +
      (Real.exp (-(q * u)) * -(q * 1) * (α * (z + u * m) + β) +
        Real.exp (-(q * u)) * (α * (1 * m))) with hF'
  have hd : ∀ u, HasDerivAt F (F' u) u := by
    intro u
    have hk : ∀ k ∈ (Finset.univ : Finset (Fin (N + 1))), HasDerivAt
        (fun u : ℝ => a k * Real.exp (((k : ℕ) : ℝ) * z) *
          Real.exp (u * (T.laplaceExponent ((k : ℕ) : ℝ) - q)))
        (a k * Real.exp (((k : ℕ) : ℝ) * z) *
          (Real.exp (u * (T.laplaceExponent ((k : ℕ) : ℝ) - q)) *
            (T.laplaceExponent ((k : ℕ) : ℝ) - q))) u := by
      intro k _
      have h1 : HasDerivAt (fun u : ℝ => u * (T.laplaceExponent ((k : ℕ) : ℝ) - q))
          (1 * (T.laplaceExponent ((k : ℕ) : ℝ) - q)) u := (hasDerivAt_id' u).mul_const _
      have h2 := (h1.exp).const_mul (a k * Real.exp (((k : ℕ) : ℝ) * z))
      rw [one_mul] at h2
      exact h2
    have he : HasDerivAt (fun u : ℝ => Real.exp (-(q * u))) (Real.exp (-(q * u)) * -(q * 1)) u :=
      ((hasDerivAt_id' u).const_mul q).neg.exp
    have hl : HasDerivAt (fun u : ℝ => α * (z + u * m) + β) (α * (1 * m)) u :=
      ((((hasDerivAt_id' u).mul_const m).const_add z).const_mul α).add_const β
    exact (HasDerivAt.fun_sum hk).add (he.mul hl)
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope F F' hh
    (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
  have hFh : F h = Real.exp (-(q * h)) * Phi T α β m h a z := by
    have hs : (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
        Real.exp (h * (T.laplaceExponent ((k : ℕ) : ℝ) - q))) =
        Real.exp (-(q * h)) * ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
          Real.exp (h * T.laplaceExponent ((k : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show h * (T.laplaceExponent ((k : ℕ) : ℝ) - q) =
        h * T.laplaceExponent ((k : ℕ) : ℝ) + -(q * h) by ring, Real.exp_add]
      ring
    simp only [hF, Phi]
    rw [hs]; ring
  have hF0 : F 0 = affExp α β a z := by
    simp only [hF, affExp, expSum, zero_mul, Real.exp_zero, mul_one, neg_zero, add_zero,
      mul_zero, one_mul]
    ring
  have hF'ξ : F' ξ = Real.exp (-(q * ξ)) * (∑ k : Fin (N + 1),
      a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
      Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (ξ * T.laplaceExponent ((k : ℕ) : ℝ)) +
      α * m - q * (α * (z + ξ * m) + β)) := by
    have hs : (∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * z) *
        (Real.exp (ξ * (T.laplaceExponent ((k : ℕ) : ℝ) - q)) *
          (T.laplaceExponent ((k : ℕ) : ℝ) - q))) =
        Real.exp (-(q * ξ)) * ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
          Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (ξ * T.laplaceExponent ((k : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show ξ * (T.laplaceExponent ((k : ℕ) : ℝ) - q) =
        ξ * T.laplaceExponent ((k : ℕ) : ℝ) + -(q * ξ) by ring, Real.exp_add]
      ring
    simp only [hF']
    rw [hs]; ring
  have hbound : F' ξ ≤ 3 / 2 * ε := by
    rw [hF'ξ]
    have h1 := hM ξ hξ.1.le
    have h2 := hδ ξ hξ.1 (hξ.2.trans hh1)
    have hnn : 0 ≤ ε + δ ξ := by linarith [neg_abs_le (δ ξ)]
    have hexp : Real.exp (-(q * ξ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hξ.1])
    calc _ ≤ Real.exp (-(q * ξ)) * (ε + δ ξ) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ ε + δ ξ := mul_le_of_le_one_left hnn hexp
      _ ≤ 3 / 2 * ε := by linarith [le_abs_self (δ ξ)]
  have hdiff : F h - F 0 = h * F' ξ := by
    rw [hξeq, sub_zero]; field_simp
  calc _ = F h - F 0 := by rw [hFh, hF0]
    _ = h * F' ξ := hdiff
    _ ≤ h * (3 / 2 * ε) := mul_le_mul_of_nonneg_left hbound hh.le

lemma Ttail {C s₁ α β : ℝ} {N : ℕ} (a : Fin (N + 1) → ℝ) {z x θ : ℝ} (hz0 : 0 ≤ z)
    (hzC : z ≤ C) (hθ : 0 ≤ θ) :
    |linExt (affExp α β a) (C + 1) s₁ (z + x) - affExp α β a (z + x)| ≤
      (|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
        ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C)) *
        Real.exp (-θ) * Real.exp (((N : ℝ) + 1 + θ) * x) := by
  set S := ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hC0 : 0 ≤ C := le_trans hz0 hzC
  have hBt : 0 ≤ |affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| + S := by positivity
  unfold linExt
  split_ifs with hle
  · simp only [sub_self, abs_zero]; positivity
  · push Not at hle
    have hx : 1 < x := by linarith
    set m : ℝ := (N : ℝ) + 1 with hm
    have hm1 : 1 ≤ m := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg _; linarith
    have hemx : 1 ≤ Real.exp (m * x) := Real.one_le_exp (by nlinarith)
    have hxle : x ≤ Real.exp (m * x) := by
      have := Real.add_one_le_exp (m * x); nlinarith
    have hg : |expSum a (z + x)| ≤ S * Real.exp (m * x) := by
      unfold expSum
      calc |∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * (z + x))|
          ≤ ∑ k : Fin (N + 1), |a k * Real.exp (((k : ℕ) : ℝ) * (z + x))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) * Real.exp (m * x) :=
            Finset.sum_le_sum fun k _ => by
              rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
              have hkN : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp k.2
              nlinarith
        _ = S * Real.exp (m * x) := by rw [hS, Finset.sum_mul]
    have hzx : 0 < z + x := by linarith
    have haff : |affExp α β a (z + x)| ≤ (|α| * (C + 1) + |β| + S) * Real.exp (m * x) := by
      unfold affExp
      have h1 : |α * (z + x) + β + expSum a (z + x)| ≤
          |α| * (z + x) + |β| + |expSum a (z + x)| := by
        calc _ ≤ |α * (z + x) + β| + |expSum a (z + x)| := abs_add_le _ _
          _ ≤ |α * (z + x)| + |β| + |expSum a (z + x)| := by
              linarith [abs_add_le (α * (z + x)) β]
          _ = _ := by rw [abs_mul, abs_of_pos hzx]
      have hCe : C ≤ C * Real.exp (m * x) := le_mul_of_one_le_right hC0 hemx
      have h2 : z + x ≤ (C + 1) * Real.exp (m * x) := by linarith
      have h3 : |α| * (z + x) ≤ |α| * ((C + 1) * Real.exp (m * x)) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have h4 : |β| ≤ |β| * Real.exp (m * x) := le_mul_of_one_le_right (abs_nonneg _) hemx
      linarith
    have hmid : |s₁ * (z + x - (C + 1))| ≤ |s₁| * Real.exp (m * x) := by
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_of_pos (by linarith)]
      linarith
    have hA : |affExp α β a (C + 1)| ≤ |affExp α β a (C + 1)| * Real.exp (m * x) :=
      le_mul_of_one_le_right (abs_nonneg _) hemx
    have htri : |affExp α β a (C + 1) + s₁ * (z + x - (C + 1)) - affExp α β a (z + x)| ≤
        |affExp α β a (C + 1)| + |s₁ * (z + x - (C + 1))| + |affExp α β a (z + x)| := by
      apply abs_le.mpr
      constructor
      · linarith [neg_abs_le (affExp α β a (C + 1)), neg_abs_le (s₁ * (z + x - (C + 1))),
          le_abs_self (affExp α β a (z + x))]
      · linarith [le_abs_self (affExp α β a (C + 1)), le_abs_self (s₁ * (z + x - (C + 1))),
          neg_abs_le (affExp α β a (z + x))]
    have hshift : Real.exp (m * x) ≤ Real.exp (-θ) * Real.exp ((m + θ) * x) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    calc _ ≤ |affExp α β a (C + 1)| + |s₁ * (z + x - (C + 1))| + |affExp α β a (z + x)| := htri
      _ ≤ (|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| + S) * Real.exp (m * x) := by
          linarith
      _ ≤ (|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| + S) *
            (Real.exp (-θ) * Real.exp ((m + θ) * x)) :=
          mul_le_mul_of_nonneg_left hshift hBt
      _ = _ := by ring

lemma chernoff {K Bt ε m h : ℝ} (hK : 0 ≤ K) (hBt : 0 ≤ Bt) (hε : 0 < ε)
    (hm : 0 ≤ m) (hh : 0 < h) (hh1 : h ≤ 1)
    (hh2 : h ≤ ε / (48 * (Bt + 1) * Real.exp (K * (1 + 2 * m ^ 2) + 2 * K)))
    {ψv : ℝ} (hψv : ψv ≤ K * (1 + (m + (Real.sqrt h)⁻¹) ^ 2)) :
    Bt * Real.exp (-(Real.sqrt h)⁻¹) * Real.exp (h * ψv) ≤ h * (ε / 2) := by
  set θ := (Real.sqrt h)⁻¹ with hθdef
  have hθ0 : 0 < θ := inv_pos.mpr (Real.sqrt_pos.mpr hh)
  have hθ2 : θ ^ 2 * h = 1 := by
    rw [hθdef, inv_pow, Real.sq_sqrt hh.le]; field_simp
  set K₁ := K * (1 + 2 * m ^ 2) + 2 * K with hK₁
  have hexp1 : h * ψv ≤ K₁ := by
    have hsq : (m + θ) ^ 2 ≤ 2 * m ^ 2 + 2 * θ ^ 2 := by nlinarith [sq_nonneg (m - θ)]
    have hKm : 0 ≤ K * (1 + 2 * m ^ 2) := by positivity
    calc h * ψv ≤ h * (K * (1 + (m + θ) ^ 2)) := mul_le_mul_of_nonneg_left hψv hh.le
      _ ≤ h * (K * (1 + 2 * m ^ 2 + 2 * θ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hK) hh.le
      _ = h * (K * (1 + 2 * m ^ 2)) + 2 * K * (θ ^ 2 * h) := by ring
      _ ≤ K₁ := by
          rw [hθ2]
          nlinarith [mul_le_mul_of_nonneg_right hh1 hKm]
  have hexpθ : Real.exp (-θ) ≤ 24 * h ^ 2 := by
    have h4 := Real.pow_div_factorial_le_exp θ hθ0.le 4
    norm_num [Nat.factorial] at h4
    have hθ4 : h ^ 2 * θ ^ 4 = 1 := by
      rw [show h ^ 2 * θ ^ 4 = (θ ^ 2 * h) ^ 2 by ring, hθ2]; norm_num
    have h1 : 1 ≤ 24 * h ^ 2 * Real.exp θ := by
      calc (1 : ℝ) = 24 * h ^ 2 * (θ ^ 4 / 24) := by rw [← hθ4]; ring
        _ ≤ 24 * h ^ 2 * Real.exp θ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hE : Real.exp (-θ) * Real.exp θ = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-θ) = Real.exp (-θ) * 1 := by ring
      _ ≤ Real.exp (-θ) * (24 * h ^ 2 * Real.exp θ) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 24 * h ^ 2 * (Real.exp (-θ) * Real.exp θ) := by ring
      _ = 24 * h ^ 2 := by rw [hE, mul_one]
  have hden : 0 < 48 * (Bt + 1) * Real.exp K₁ := by positivity
  have hh2' : h * (48 * (Bt + 1) * Real.exp K₁) ≤ ε := (le_div_iff₀ hden).mp hh2
  have heK : 0 < Real.exp K₁ := Real.exp_pos _
  calc Bt * Real.exp (-θ) * Real.exp (h * ψv) ≤ Bt * (24 * h ^ 2) * Real.exp K₁ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hexpθ hBt) (Real.exp_le_exp.mpr hexp1)
          (Real.exp_pos _).le (by positivity)
    _ ≤ (Bt + 1) * (24 * h ^ 2) * Real.exp K₁ := by
        have : 0 ≤ 24 * h ^ 2 * Real.exp K₁ := by positivity
        nlinarith
    _ = h * (24 * (Bt + 1) * Real.exp K₁ * h) := by ring
    _ ≤ h * (ε / 2) := mul_le_mul_of_nonneg_left (by nlinarith) hh.le


end AvramDividend.BailOut.VF.StepAux

namespace AvramDividend.BailOut.VF.StepAux

open AvramDividend.BailOut AvramDividend.BailOut.VF

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

lemma expect_eq (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {C : ℝ} (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) {s t : ℝ≥0} (hst : s < t)
    {V Z : Ω → ℝ} (hV : Measurable[𝓕 s] V) (hZ : Measurable[𝓕 s] Z)
    (hV01 : ∀ ω, V ω = 0 ∨ V ω = 1) (hZb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) :
    Integrable (fun ω => V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) P ∧
    ∫ ω, V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P =
      ∫ ω, V ω * Phi Lv.triplet α β Lv.psiDerivZero ((t : ℝ) - s) a (Z ω) ∂P ∧
    Integrable (fun ω => V ω * Phi Lv.triplet α β Lv.psiDerivZero ((t : ℝ) - s) a (Z ω)) P ∧
    Integrable (fun ω => V ω * affExp α β a (Z ω)) P := by
  set T := Lv.triplet with hT
  set mm := Lv.psiDerivZero with hmm
  have hVm : Measurable V := hV.mono (𝓕.le s) le_rfl
  have hZm : Measurable Z := hZ.mono (𝓕.le s) le_rfl
  have hΔm : Measurable (fun ω => Lv.X t ω - Lv.X s ω) :=
    (StepAux.Xm Lv t).sub (StepAux.Xm Lv s)
  have hV1 : ∀ ω, |V ω| ≤ 1 := fun ω => by rcases hV01 ω with h | h <;> simp [h]
  have hVint : Integrable V P := bddInt hVm hV1
  -- the weights `V e^{kZ}`
  have hWm : ∀ k : Fin (N + 1),
      Measurable[𝓕 s] (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) :=
    fun k => hV.mul (Real.measurable_exp.comp (measurable_const.mul hZ))
  have hWb : ∀ k : Fin (N + 1), ∀ ω, |V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)| ≤
      Real.exp (((k : ℕ) : ℝ) * C) := by
    intro k ω
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |V ω| * Real.exp (((k : ℕ) : ℝ) * Z ω) ≤ 1 * Real.exp (((k : ℕ) : ℝ) * C) :=
        mul_le_mul (hV1 ω) (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (hZb ω).2 (Nat.cast_nonneg _))) (Real.exp_pos _).le
          zero_le_one
      _ = _ := one_mul _
  have hWmeas : ∀ k : Fin (N + 1),
      Measurable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) :=
    fun k => (hWm k).mono (𝓕.le s) le_rfl
  have hWint : ∀ k : Fin (N + 1),
      Integrable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) P := fun k =>
    bddInt (hWmeas k) (hWb k)
  have hAm : Measurable (fun ω => V ω * (α * Z ω + β)) :=
    hVm.mul ((measurable_const.mul hZm).add measurable_const)
  have hAb : ∀ ω, |V ω * (α * Z ω + β)| ≤ |α| * C + |β| := by
    intro ω; rw [abs_mul]
    have h1 : |α * Z ω + β| ≤ |α| * C + |β| := by
      calc |α * Z ω + β| ≤ |α * Z ω| + |β| := abs_add_le _ _
        _ = |α| * Z ω + |β| := by rw [abs_mul, abs_of_nonneg (hZb ω).1]
        _ ≤ |α| * C + |β| := by nlinarith [abs_nonneg α, (hZb ω).2]
    calc |V ω| * |α * Z ω + β| ≤ 1 * (|α| * C + |β|) :=
        mul_le_mul (hV1 ω) h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hAint : Integrable (fun ω => V ω * (α * Z ω + β)) P := bddInt hAm hAb
  -- increments
  have hprod : ∀ k : Fin (N + 1), Integrable (fun ω => V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω))) P := fun k =>
    (incr_exp Lv hst.le (Nat.cast_nonneg (α := ℝ) (k : ℕ))).1.bdd_mul
      (hWmeas k).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hWb k ω)
  have hstep : ∀ k : Fin (N + 1), ∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω)) ∂P =
      (∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ)) := by
    intro k
    rw [factor Lv hst.le _ (hWm k) (fun x => Real.exp (((k : ℕ) : ℝ) * x)) (by fun_prop),
      (incr_exp Lv hst.le (Nat.cast_nonneg (α := ℝ) (k : ℕ))).2]
  have hΔint : Integrable (fun ω => Lv.X t ω - Lv.X s ω) P :=
    (incr_ident Lv hst.le).integrable_iff.mpr (intX Lv hL _)
  have hmeanΔ : ∫ ω, (Lv.X t ω - Lv.X s ω) ∂P = ((t : ℝ) - s) * mm := by
    rw [(incr_ident Lv hst.le).integral_eq, mean_lin Lv hL, NNReal.coe_sub hst.le]
  have hVΔ : ∫ ω, V ω * (Lv.X t ω - Lv.X s ω) ∂P = (∫ ω, V ω ∂P) * (((t : ℝ) - s) * mm) := by
    rw [← hmeanΔ]; exact factor Lv hst.le V hV (fun x => x) measurable_id
  have hVΔint : Integrable (fun ω => V ω * (Lv.X t ω - Lv.X s ω)) P :=
    hΔint.bdd_mul hVm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hV1 ω)
  -- `E[V g(Z + Δ)]`
  have hsumA : Integrable (fun ω => ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω)))) P :=
    integrable_finsetSum _ fun k _ => (hprod k).const_mul _
  have hfunA : (fun ω => V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) = fun ω =>
      (V ω * (α * Z ω + β) + α * (V ω * (Lv.X t ω - Lv.X s ω))) +
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
        Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω))) := by
    funext ω
    have e : V ω * expSum a (Z ω + (Lv.X t ω - Lv.X s ω)) =
        ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
          Real.exp (((k : ℕ) : ℝ) * (Lv.X t ω - Lv.X s ω))) := by
      unfold expSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_add, Real.exp_add]; ring
    rw [← e]; unfold affExp; ring
  have hA2 : Integrable (fun ω => V ω * (α * Z ω + β) + α * (V ω * (Lv.X t ω - Lv.X s ω))) P :=
    hAint.add (hVΔint.const_mul α)
  have hintA : Integrable (fun ω => V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) P := by
    rw [hfunA]; exact hA2.add hsumA
  have hEA : ∫ ω, V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P =
      (∫ ω, V ω * (α * Z ω + β) ∂P + α * ((∫ ω, V ω ∂P) * (((t : ℝ) - s) * mm))) +
      ∑ k : Fin (N + 1), a k * ((∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ))) := by
    rw [hfunA, integral_add hA2 hsumA, integral_add hAint (hVΔint.const_mul α),
      integral_const_mul, hVΔ, integral_finsetSum _ (fun k _ => (hprod k).const_mul _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, hstep k]
  -- `E[V Φ(Z)]`
  have hsumΦ : Integrable (fun ω => ∑ k : Fin (N + 1), a k * (V ω *
      Real.exp (((k : ℕ) : ℝ) * Z ω) *
      Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ)))) P :=
    integrable_finsetSum _ fun k _ => ((hWint k).mul_const _).const_mul _
  have hfunΦ : (fun ω => V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω)) = fun ω =>
      (V ω * (α * Z ω + β) + (α * (((t : ℝ) - s) * mm)) * V ω) +
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ))) := by
    funext ω
    have e : V ω * ∑ k : Fin (N + 1), a k * Real.exp (((k : ℕ) : ℝ) * Z ω) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ)) =
        ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) *
          Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← e]; unfold Phi; ring
  have hΦ2 : Integrable (fun ω => V ω * (α * Z ω + β) + (α * (((t : ℝ) - s) * mm)) * V ω) P :=
    hAint.add (hVint.const_mul _)
  have hintΦ : Integrable (fun ω => V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω)) P := by
    rw [hfunΦ]; exact hΦ2.add hsumΦ
  have hEΦ : ∫ ω, V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω) ∂P =
      (∫ ω, V ω * (α * Z ω + β) ∂P + (α * (((t : ℝ) - s) * mm)) * ∫ ω, V ω ∂P) +
      ∑ k : Fin (N + 1), a k * ((∫ ω, V ω * Real.exp (((k : ℕ) : ℝ) * Z ω) ∂P) *
        Real.exp (((t : ℝ) - s) * T.laplaceExponent ((k : ℕ) : ℝ))) := by
    rw [hfunΦ, integral_add hΦ2 hsumΦ, integral_add hAint (hVint.const_mul _),
      integral_const_mul, integral_finsetSum _ (fun k _ => ((hWint k).mul_const _).const_mul _)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_mul_const]
  have hEAΦ : ∫ ω, V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P =
      ∫ ω, V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω) ∂P := by
    rw [hEA, hEΦ]; ring
  -- `E[V g(Z)]`
  have hsumg : Integrable (fun ω =>
      ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω))) P :=
    integrable_finsetSum _ fun k _ => (hWint k).const_mul _
  have hfung : (fun ω => V ω * affExp α β a (Z ω)) = fun ω =>
      V ω * (α * Z ω + β) + ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) := by
    funext ω
    have e : V ω * expSum a (Z ω) =
        ∑ k : Fin (N + 1), a k * (V ω * Real.exp (((k : ℕ) : ℝ) * Z ω)) := by
      unfold expSum; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [← e]; unfold affExp; ring
  have hintg : Integrable (fun ω => V ω * affExp α β a (Z ω)) P := by
    rw [hfung]; exact hAint.add hsumg
  exact ⟨hintA, hEAΦ, hintΦ, hintg⟩

lemma main_part (T : LevyTriplet) {q C ε h₁ mm : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (δf : ℝ → ℝ)
    (hMb : ∀ z : ℝ, 0 ≤ z → z ≤ C → ∀ u : ℝ, 0 ≤ u →
      ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (u * T.laplaceExponent ((k : ℕ) : ℝ)) +
        α * mm - q * (α * (z + u * mm) + β) ≤ ε + δf u)
    (hδb : ∀ u : ℝ, 0 < u → u < h₁ → |δf u| ≤ ε / 2) {s t : ℝ≥0} (hh : 0 < (t : ℝ) - s)
    (hh1 : (t : ℝ) - s < h₁) {V Z : Ω → ℝ}
    (hV01 : ∀ ω, V ω = 0 ∨ V ω = 1) (hZb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C)
    (hintΦ : Integrable (fun ω => V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω)) P)
    (hintg : Integrable (fun ω => V ω * affExp α β a (Z ω)) P) :
    Real.exp (-(q * ((t : ℝ) - s))) *
      ∫ ω, V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω) ∂P -
      ∫ ω, V ω * affExp α β a (Z ω) ∂P ≤ ((t : ℝ) - s) * (3 / 2 * ε) := by
  have hpt : ∀ ω, V ω * (Real.exp (-(q * ((t : ℝ) - s))) *
      Phi T α β mm ((t : ℝ) - s) a (Z ω) - affExp α β a (Z ω)) ≤
      ((t : ℝ) - s) * (3 / 2 * ε) := by
    intro ω
    rcases hV01 ω with h0 | h1
    · rw [h0, zero_mul]; positivity
    · rw [h1, one_mul]
      exact MV T hq hε a δf (hMb (Z ω) (hZb ω).1 (hZb ω).2) hδb hh hh1
  have hfunC : (fun ω => V ω * (Real.exp (-(q * ((t : ℝ) - s))) *
      Phi T α β mm ((t : ℝ) - s) a (Z ω) - affExp α β a (Z ω))) = fun ω =>
      Real.exp (-(q * ((t : ℝ) - s))) * (V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω)) -
        V ω * affExp α β a (Z ω) := by
    funext ω; ring
  have hintC : Integrable (fun ω => V ω * (Real.exp (-(q * ((t : ℝ) - s))) *
      Phi T α β mm ((t : ℝ) - s) a (Z ω) - affExp α β a (Z ω))) P := by
    rw [hfunC]; exact (hintΦ.const_mul _).sub hintg
  have hmain : Real.exp (-(q * ((t : ℝ) - s))) *
      ∫ ω, V ω * Phi T α β mm ((t : ℝ) - s) a (Z ω) ∂P -
      ∫ ω, V ω * affExp α β a (Z ω) ∂P ≤ ((t : ℝ) - s) * (3 / 2 * ε) := by
    have := integral_mono hintC (integrable_const _) hpt
    rw [hfunC, integral_sub (hintΦ.const_mul _) hintg, integral_const_mul] at this
    simpa using this
  exact hmain

lemma tail_part (Lv : SpectrallyNegativeLevy P 𝓕) {q C ε K : ℝ} (hq : 0 < q) (hC : 0 < C) (hε : 0 < ε)
    (hK0 : 0 ≤ K) (hK : ∀ θ : ℝ, 0 ≤ θ → Lv.triplet.laplaceExponent θ ≤ K * (1 + θ ^ 2))
    (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ) (s₁ : ℝ) {s t : ℝ≥0} (hst : s < t)
    (hh2 : (t : ℝ) - s < min 1 (ε / (48 * ((|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C)) + 1) *
      Real.exp (K * (1 + 2 * ((N : ℝ) + 1) ^ 2) + 2 * K))))
    {V Z : Ω → ℝ} (hV : Measurable[𝓕 s] V) (hZ : Measurable[𝓕 s] Z)
    (hV01 : ∀ ω, V ω = 0 ∨ V ω = 1) (hZb : ∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) :
    Integrable (fun ω => V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)))) P ∧
    Real.exp (-(q * ((t : ℝ) - s))) * ∫ ω, V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) ∂P ≤
      ((t : ℝ) - s) * (ε / 2) := by
  set T := Lv.triplet with hT
  set mN : ℝ := (N : ℝ) + 1 with hmN
  have hm0 : 0 ≤ mN := by positivity
  have hBt0 : 0 ≤ |affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) := by
    have : 0 ≤ ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    positivity
  set Bt : ℝ := |affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) with hBt
  have hst' : (s : ℝ) < t := hst
  have hh : 0 < (t : ℝ) - s := sub_pos.mpr hst'
  have hVm : Measurable V := hV.mono (𝓕.le s) le_rfl
  have hZm : Measurable Z := hZ.mono (𝓕.le s) le_rfl
  have hΔm : Measurable (fun ω => Lv.X t ω - Lv.X s ω) :=
    (Xm Lv t).sub (Xm Lv s)
  have hV1 : ∀ ω, |V ω| ≤ 1 := fun ω => by rcases hV01 ω with h | h <;> simp [h]
  have hgc : Continuous (affExp α β a) := by
    have : affExp α β a = fun y => α * y + β + expSum a y := rfl
    rw [this]; unfold expSum; fun_prop
  have hGm : Measurable (linExt (affExp α β a) (C + 1) s₁) := by
    unfold linExt
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      hgc.measurable (by fun_prop)
  set θ : ℝ := (Real.sqrt ((t : ℝ) - s))⁻¹ with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hTb : ∀ θ' : ℝ, 0 ≤ θ' → ∀ ω, |V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)))| ≤
      Bt * Real.exp (-θ') * Real.exp ((mN + θ') * (Lv.X t ω - Lv.X s ω)) := by
    intro θ' hθ' ω
    rw [abs_mul]
    calc _ ≤ 1 * (Bt * Real.exp (-θ') * Real.exp ((mN + θ') * (Lv.X t ω - Lv.X s ω))) :=
          mul_le_mul (hV1 ω) (Ttail a (hZb ω).1 (hZb ω).2 hθ') (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hTm : Measurable (fun ω => V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)))) :=
    hVm.mul ((hGm.comp (hZm.add hΔm)).sub (hgc.measurable.comp (hZm.add hΔm)))
  have hTint : Integrable (fun ω => V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)))) P :=
    ((incr_exp Lv hst.le (show 0 ≤ mN + 0 by linarith)).1.const_mul
      (Bt * Real.exp (-0))).mono' hTm.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hTb 0 le_rfl ω)
  have hTle : ∫ ω, V ω * (linExt (affExp α β a) (C + 1) s₁
      (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) ∂P ≤
      Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * T.laplaceExponent (mN + θ)) := by
    have hi := incr_exp Lv hst.le (show 0 ≤ mN + θ by positivity)
    calc _ ≤ ∫ ω, Bt * Real.exp (-θ) * Real.exp ((mN + θ) * (Lv.X t ω - Lv.X s ω)) ∂P :=
          integral_mono hTint (hi.1.const_mul _) fun ω => (le_abs_self _).trans (hTb θ hθ0 ω)
      _ = _ := by rw [integral_const_mul, hi.2]
  have hchern := chernoff hK0 hBt0 hε hm0 hh (hh2.le.trans (min_le_left _ _))
    (hh2.le.trans (min_le_right _ _)) (hK (mN + θ) (by positivity))
  refine ⟨hTint, ?_⟩
  have hBnd0 : 0 ≤ Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * T.laplaceExponent (mN + θ)) :=
    mul_nonneg (mul_nonneg hBt0 (Real.exp_pos _).le) (Real.exp_pos _).le
  have hexp1 : Real.exp (-(q * ((t : ℝ) - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  calc _ ≤ Real.exp (-(q * ((t : ℝ) - s))) *
        (Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * T.laplaceExponent (mN + θ))) :=
        mul_le_mul_of_nonneg_left hTle (Real.exp_pos _).le
    _ ≤ Bt * Real.exp (-θ) * Real.exp (((t : ℝ) - s) * T.laplaceExponent (mN + θ)) :=
        mul_le_of_le_one_left hBnd0 hexp1
    _ ≤ _ := hchern

end AvramDividend.BailOut.VF.StepAux


namespace AvramDividend.BailOut.VF

open AvramDividend.BailOut

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem step_affine (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {C ε r : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r)
    (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β) ≤ ε)
    (s₁ : ℝ) :
    StepProp Lv q C ε (affExp α β a) (linExt (affExp α β a) (C + 1) s₁) := by
  obtain ⟨K, hK0, hK⟩ := StepAux.psi_bound Lv
  set T := Lv.triplet with hT
  set mm := Lv.psiDerivZero with hmm
  set r₁ : ℝ := min r 1 with hr₁def
  have hr₁0 : 0 < r₁ := lt_min hr one_pos
  have hd0 : 0 < 1 - Real.exp (-r₁) := by
    have := Real.exp_lt_exp.mpr (show -r₁ < 0 by linarith)
    rw [Real.exp_zero] at this; linarith
  set c₁ : ℝ := ((1 - Real.exp (-r₁)) ^ 2)⁻¹ with hc₁def
  have hc₁ : 0 ≤ c₁ := by positivity
  have hgap : ∀ x : ℝ, r₁ < |x| → 1 ≤ c₁ * (Real.exp x - 1) ^ 2 := by
    intro x hx
    have h1 := StepAux.gap hr₁0 hx
    calc (1 : ℝ) = c₁ * (1 - Real.exp (-r₁)) ^ 2 := by
          rw [hc₁def, inv_mul_cancel₀ (by positivity)]
      _ ≤ c₁ * (Real.exp x - 1) ^ 2 := mul_le_mul_of_nonneg_left h1 hc₁
  set K₀ := ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
    Real.exp (((k : ℕ) : ℝ) * (C + 1)) with hK₀
  set K₂ := |α * mm| + |q * β| + |q * α| * C with hK₂
  set δ : ℝ := ε / (4 * (|q * α| + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδε : |q * α| * δ ≤ ε / 4 := by
    have h4 : δ * (4 * (|q * α| + 1)) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith [abs_nonneg (q * α)]
  set δf : ℝ → ℝ := fun u => c₁ * ((K₀ + K₂) * StepAux.stpQ T 0 u +
    ∑ k : Fin (N + 1), |a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q)| *
      Real.exp (((k : ℕ) : ℝ) * C) * StepAux.stpQ T ((k : ℕ) : ℝ) u) +
    |q * α| * (StepAux.stpQ T 0 u / δ + δ - u * mm) with hδf
  have hδc : Continuous δf := by simp only [hδf, StepAux.stpQ]; fun_prop
  have hQ0 : ∀ k : ℝ, StepAux.stpQ T k 0 = 0 := fun k => by norm_num [StepAux.stpQ]
  have hδ0 : δf 0 = |q * α| * δ := by simp only [hδf, hQ0]; simp
  obtain ⟨h₁, hh₁, hh₁'⟩ := Metric.continuousAt_iff.mp hδc.continuousAt (ε / 4) (by linarith)
  have hδb : ∀ u : ℝ, 0 < u → u < h₁ → |δf u| ≤ ε / 2 := by
    intro u hu hu1
    have := hh₁' (x := u) (by rw [Real.dist_eq, sub_zero, abs_of_pos hu]; exact hu1)
    rw [Real.dist_eq, hδ0] at this
    have h0 : 0 ≤ |q * α| * δ := by positivity
    calc |δf u| = |(δf u - |q * α| * δ) + |q * α| * δ| := by ring_nf
      _ ≤ |δf u - |q * α| * δ| + |(|q * α| * δ)| := abs_add_le _ _
      _ ≤ ε / 2 := by rw [abs_of_nonneg h0]; linarith
  have hBt0 : 0 ≤ |affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) := by
    have : 0 ≤ ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    positivity
  set h₂ : ℝ := min 1 (ε / (48 * ((|affExp α β a (C + 1)| + |s₁| + |α| * (C + 1) + |β| +
      ∑ k : Fin (N + 1), |a k| * Real.exp (((k : ℕ) : ℝ) * C)) + 1) *
      Real.exp (K * (1 + 2 * ((N : ℝ) + 1) ^ 2) + 2 * K))) with hh₂def
  have hh₂ : 0 < h₂ := lt_min one_pos (by positivity)
  have hMb : ∀ z : ℝ, 0 ≤ z → z ≤ C → ∀ u : ℝ, 0 ≤ u →
      ∑ k : Fin (N + 1), a k * (T.laplaceExponent ((k : ℕ) : ℝ) - q) *
        Real.exp (((k : ℕ) : ℝ) * z) * Real.exp (u * T.laplaceExponent ((k : ℕ) : ℝ)) +
        α * mm - q * (α * (z + u * mm) + β) ≤ ε + δf u := fun z hz0 hzC u hu =>
    StepAux.M Lv hL hε hδ (min_le_left r 1) (min_le_right r 1) hc₁ hgap a hgen hz0 hzC ⟨u, hu⟩
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, ?_⟩
  intro s t hst hlt V Z hV hZ hV01 hZb
  have hst' : (s : ℝ) < t := hst
  have hh : 0 < (t : ℝ) - s := sub_pos.mpr hst'
  have hh1 : (t : ℝ) - s < h₁ := lt_of_lt_of_le hlt (min_le_left _ _)
  have hh2 : (t : ℝ) - s < h₂ := lt_of_lt_of_le hlt (min_le_right _ _)
  obtain ⟨hintA, hEAΦ, hintΦ, hintg⟩ := StepAux.expect_eq Lv hL α β a hst hV hZ hV01 hZb
  have hmain := StepAux.main_part T hq hε α β a δf hMb hδb hh hh1 hV01 hZb hintΦ hintg
  obtain ⟨hTint, htail⟩ := StepAux.tail_part Lv hq hC hε hK0 hK α β a s₁ hst hh2 hV hZ hV01 hZb
  have hfull : (fun ω => V ω * linExt (affExp α β a) (C + 1) s₁ (Z ω + (Lv.X t ω - Lv.X s ω))) =
      fun ω => V ω * affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω)) +
        V ω * (linExt (affExp α β a) (C + 1) s₁
        (Z ω + (Lv.X t ω - Lv.X s ω)) - affExp α β a (Z ω + (Lv.X t ω - Lv.X s ω))) := by
    funext ω; ring
  refine ⟨by rw [hfull]; exact hintA.add hTint, ?_⟩
  rw [hfull, integral_add hintA hTint, hEAΦ, mul_add]
  linarith


/-- Lower version (apply `step_affine` to `-g`). -/
theorem step_affine_lower (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {C ε r : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r)
    (α β : ℝ) {N : ℕ} (a : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      -ε ≤ expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β))
    (s₁ : ℝ) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ (s t : ℝ≥0), s < t → (t : ℝ) - s < h₀ →
      ∀ (V Z : Ω → ℝ), Measurable[𝓕 s] V → Measurable[𝓕 s] Z →
        (∀ ω, V ω = 0 ∨ V ω = 1) → (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ C) →
        Integrable (fun ω => V ω * linExt (affExp α β a) (C + 1) s₁
          (Z ω + (Lv.X t ω - Lv.X s ω))) P ∧
        -(((t : ℝ) - s) * (2 * ε)) ≤
          Real.exp (-(q * ((t : ℝ) - s))) *
            ∫ ω, V ω * linExt (affExp α β a) (C + 1) s₁ (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P -
          ∫ ω, V ω * affExp α β a (Z ω) ∂P := by
  have hnL : ∀ y, expSumL Lv.triplet q (fun k => -a k) y = -expSumL Lv.triplet q a y := by
    intro y; unfold expSumL; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnS : ∀ y, expSum (fun k => -a k) y = -expSum a y := by
    intro y; unfold expSum; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hnA : ∀ y, affExp (-α) (-β) (fun k => -a k) y = -affExp α β a y := by
    intro y; unfold affExp; rw [hnS]; ring
  have hnG : ∀ y, linExt (affExp (-α) (-β) (fun k => -a k)) (C + 1) (-s₁) y =
      -linExt (affExp α β a) (C + 1) s₁ y := by
    intro y; unfold linExt; split_ifs <;> simp only [hnA] <;> ring
  obtain ⟨h₀, hh₀, H⟩ := step_affine Lv hL hq hC hε hr (-α) (-β) (fun k => -a k)
    (fun y hy1 hy2 => by
      have e : expSumL Lv.triplet q (fun k => -a k) y + -α * Lv.psiDerivZero -
          q * (-α * y + -β) =
          -(expSumL Lv.triplet q a y + α * Lv.psiDerivZero - q * (α * y + β)) := by
        rw [hnL]; ring
      rw [e]; linarith [hgen y hy1 hy2]) (-s₁)
  refine ⟨h₀, hh₀, fun s t hst hlt V Z hV hZ hV01 hZb => ?_⟩
  obtain ⟨hi, hle⟩ := H s t hst hlt V Z hV hZ hV01 hZb
  simp only [hnG, hnA, mul_neg, integral_neg] at hi hle
  refine ⟨?_, by linarith⟩
  refine hi.neg.congr (ae_of_all _ fun ω => ?_)
  simp

end AvramDividend.BailOut.VF



/-!
# T1 module Step: two-sided one-step property for `affine + exponential sum`

If `|expSumL c y + α ψ'(0+) - q(α y + β)| ≤ ε` on `[-r, C + r]`, then the one-step property holds
for `g = affExp α β c` and for `-g` (with the linear extension `linExt g (C+1) s₁` and its
negative).

Proof (phase 2): import `Solutions.VF_Step` and apply `VF.step_affine` twice: to `(α, β, c)`
(upper half of the hypothesis) and to `(-α, -β, -c)`, using
`affExp (-α) (-β) (-c) = -affExp α β c`, `expSumL (-c) = -expSumL c` and
`linExt (fun y => -g y) M (-s) = fun y => -linExt g M s y` (lower half of the hypothesis).
-/

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace AvramDividend.BailOut.T1

open AvramDividend.BailOut AvramDividend.BailOut.VF

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ}

theorem step_two_sided_core (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {C ε r : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r)
    (α β : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      |expSumL Lv.triplet q c y + α * Lv.psiDerivZero - q * (α * y + β)| ≤ ε)
    (s₁ : ℝ) :
    StepProp Lv q C ε (affExp α β c) (linExt (affExp α β c) (C + 1) s₁) ∧
      StepProp Lv q C ε (fun y => -affExp α β c y)
        (fun y => -linExt (affExp α β c) (C + 1) s₁ y) := by
  refine ⟨step_affine Lv hL hq hC hε hr α β c (fun y h1 h2 => (abs_le.mp (hgen y h1 h2)).2) s₁, ?_⟩
  obtain ⟨h₀, hh₀, H⟩ := step_affine_lower Lv hL hq hC hε hr α β c
    (fun y h1 h2 => (abs_le.mp (hgen y h1 h2)).1) s₁
  refine ⟨h₀, hh₀, fun s t hst hlt V Z hV hZ hV01 hZb => ?_⟩
  obtain ⟨hint, hle⟩ := H s t hst hlt V Z hV hZ hV01 hZb
  refine ⟨?_, ?_⟩
  · have := hint.neg
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.neg_apply]; ring
  · have e1 : (∫ ω, V ω * (fun y => -linExt (affExp α β c) (C + 1) s₁ y)
        (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P) =
        -∫ ω, V ω * linExt (affExp α β c) (C + 1) s₁ (Z ω + (Lv.X t ω - Lv.X s ω)) ∂P := by
      rw [← integral_neg]; congr 1; funext ω; ring
    have e2 : (∫ ω, V ω * (fun y => -affExp α β c y) (Z ω) ∂P) =
        -∫ ω, V ω * affExp α β c (Z ω) ∂P := by
      rw [← integral_neg]; congr 1; funext ω; ring
    rw [e1, e2]; linarith

end AvramDividend.BailOut.T1



open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

open AvramDividend.BailOut AvramDividend.BailOut.VF AvramDividend.BailOut.T1 in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 mΩ} (Lv : SpectrallyNegativeLevy P 𝓕) (hL : Lv.StandingAssumptions)
    {q : ℝ} (hq : 0 < q) {C ε r : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r)
    (α β : ℝ) {N : ℕ} (c : Fin (N + 1) → ℝ)
    (hgen : ∀ y : ℝ, -r ≤ y → y ≤ C + r →
      |expSumL Lv.triplet q c y + α * Lv.psiDerivZero - q * (α * y + β)| ≤ ε)
    (s₁ : ℝ) :
    StepProp Lv q C ε (affExp α β c) (linExt (affExp α β c) (C + 1) s₁) ∧
      StepProp Lv q C ε (fun y => -affExp α β c y)
        (fun y => -linExt (affExp α β c) (C + 1) s₁ y) := by
  apply AvramDividend.BailOut.T1.step_two_sided_core <;> assumption

