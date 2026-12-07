-- Prove2me | solution 1 for StochGradTrack.Const.lemma_3_contraction
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:53:26.956815+00:00
-- url     : https://prove2.me/submissions/b2e6f7b2-5ca9-4ea9-8b01-40859ff2cd68

import Mathlib
import Definitions.hex_c3.hex_11.Def_StochGradTrack_Const_Model

open StochGradTrack.Const

/-- Mean value form along a segment: `F (y + v) - F y - ⟨G y, v⟩ = ⟨G (y + c v) - G y, v⟩`. -/
theorem sgt3_mvt {p : ℕ} (F : E p → ℝ) (G : E p → E p) (hG : ∀ z, HasGradientAt F (G z) z)
    (K : ℝ) (y v : E p) : ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      F (y + v) - F y - inner ℝ (G y) v - K / 2 * ‖v‖ ^ 2
        = inner ℝ (G (y + c • v) - G y) v - K * c * ‖v‖ ^ 2 := by
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => F (y + t • v) - t * inner ℝ (G y) v - K / 2 * ‖v‖ ^ 2 * t ^ 2)
      (inner ℝ (G (y + t • v)) v - inner ℝ (G y) v - K / 2 * ‖v‖ ^ 2 * (2 * t)) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => y + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add y
    have h1 := (hG (y + t • v)).hasFDerivAt.comp_hasDerivAt t hl
    have h2 := (hasDerivAt_id t).mul_const (inner ℝ (G y) v)
    have h3 := ((hasDerivAt_pow 2 t).const_mul (K / 2 * ‖v‖ ^ 2))
    refine ((h1.sub h2).sub h3).congr_deriv ?_
    simp only [InnerProductSpace.toDual_apply_apply]
    ring
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => F (y + t • v) - t * inner ℝ (G y) v - K / 2 * ‖v‖ ^ 2 * t ^ 2)
    (fun t => inner ℝ (G (y + t • v)) v - inner ℝ (G y) v - K / 2 * ‖v‖ ^ 2 * (2 * t))
    zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  refine ⟨c, hc, ?_⟩
  rw [inner_sub_left]
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, one_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_one, mul_one] at hcd
  linarith

theorem sgt3_lower {p : ℕ} (F : E p → ℝ) (G : E p → E p) (hG : ∀ z, HasGradientAt F (G z) z)
    (μ : ℝ) (hmono : ∀ x x' : E p, μ * ‖x - x'‖ ^ 2 ≤ inner ℝ (G x - G x') (x - x'))
    (y v : E p) : F y + inner ℝ (G y) v + μ / 2 * ‖v‖ ^ 2 ≤ F (y + v) := by
  obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := sgt3_mvt F G hG μ y v
  have := hmono (y + c • v) y
  simp only [add_sub_cancel_left, norm_smul, inner_smul_right, Real.norm_eq_abs,
    abs_of_pos hc0] at this
  have h' : c * (μ * c * ‖v‖ ^ 2) ≤ c * inner ℝ (G (y + c • v) - G y) v := by
    linarith [this]
  have := le_of_mul_le_mul_left h' hc0
  linarith

theorem sgt3_upper {p : ℕ} (F : E p → ℝ) (G : E p → E p) (hG : ∀ z, HasGradientAt F (G z) z)
    (L : ℝ) (hlip : ∀ x x' : E p, ‖G x - G x'‖ ≤ L * ‖x - x'‖)
    (y v : E p) : F (y + v) ≤ F y + inner ℝ (G y) v + L / 2 * ‖v‖ ^ 2 := by
  obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := sgt3_mvt F G hG L y v
  have h1 := hlip (y + c • v) y
  have h2 := real_inner_le_norm (G (y + c • v) - G y) v
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc0] at h1
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
  nlinarith

/-- Co-coercivity from a supporting lower bound and an `ℓ`-quadratic upper bound. -/
theorem sgt3_cocoercive {p : ℕ} (H : E p → ℝ) (D : E p → E p) (ℓ : ℝ)
    (hlb : ∀ y v, H y + inner ℝ (D y) v ≤ H (y + v))
    (hub : ∀ y v, H (y + v) ≤ H y + inner ℝ (D y) v + ℓ / 2 * ‖v‖ ^ 2) (a b : E p) (t : ℝ) :
    (2 * t - ℓ * t ^ 2) * ‖D b - D a‖ ^ 2 ≤ inner ℝ (D b - D a) (b - a) := by
  have h1 := hlb a (b - t • (D b - D a) - a)
  rw [show a + (b - t • (D b - D a) - a) = b - t • (D b - D a) by abel] at h1
  have h2 := hub b (-(t • (D b - D a)))
  rw [show b + -(t • (D b - D a)) = b - t • (D b - D a) by abel] at h2
  have h3 := hlb b (a - t • (D a - D b) - b)
  rw [show b + (a - t • (D a - D b) - b) = a - t • (D a - D b) by abel] at h3
  have h4 := hub a (-(t • (D a - D b)))
  rw [show a + -(t • (D a - D b)) = a - t • (D a - D b) by abel] at h4
  simp only [inner_sub_right, inner_sub_left, inner_neg_right, inner_smul_right, norm_neg,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1 h2 h3 h4 ⊢
  rw [norm_sub_rev (D a) (D b)] at h4
  have e1 : ‖D b - D a‖ ^ 2 = inner ℝ (D b) (D b) - inner ℝ (D b) (D a)
      - inner ℝ (D a) (D b) + inner ℝ (D a) (D a) := by
    rw [← real_inner_self_eq_norm_sq]; simp only [inner_sub_right, inner_sub_left]; ring
  rw [e1] at h2 h4 ⊢
  simp only [real_inner_comm (D a) (D b)] at h1 h2 h3 h4 ⊢
  linear_combination h1 + h2 + h3 + h4

theorem sgt3_contract {p : ℕ} (F : E p → ℝ) (G : E p → E p) (hG : ∀ z, HasGradientAt F (G z) z)
    (μ L : ℝ) (hmono : ∀ x x' : E p, μ * ‖x - x'‖ ^ 2 ≤ inner ℝ (G x - G x') (x - x'))
    (hlip : ∀ x x' : E p, ‖G x - G x'‖ ≤ L * ‖x - x'‖) (xstar : E p)
    (hmin : ∀ x, F xstar ≤ F x) (α : ℝ) (hα : 0 < α) (hc : 0 < 1 - α * μ)
    (hαμL : α * (μ + L) ≤ 2) (x : E p) :
    ‖x - α • G x - xstar‖ ≤ (1 - α * μ) * ‖x - xstar‖ := by
  have hG0 : G xstar = 0 := by
    have hloc : IsLocalMin F xstar := Filter.Eventually.of_forall hmin
    have := hloc.hasFDerivAt_eq_zero (hG xstar).hasFDerivAt
    simpa using this
  set H : E p → ℝ := fun z => F z - μ / 2 * ‖z‖ ^ 2 with hH
  set D : E p → E p := fun z => G z - μ • z with hD
  have hlb : ∀ y v, H y + inner ℝ (D y) v ≤ H (y + v) := by
    intro y v
    have := sgt3_lower F G hG μ hmono y v
    simp only [hH, hD, inner_sub_left, inner_smul_left, norm_add_sq_real]
    simp only [conj_trivial]
    nlinarith
  have hub : ∀ y v, H (y + v) ≤ H y + inner ℝ (D y) v + (L - μ) / 2 * ‖v‖ ^ 2 := by
    intro y v
    have := sgt3_upper F G hG L hlip y v
    simp only [hH, hD, inner_sub_left, inner_smul_left, norm_add_sq_real]
    simp only [conj_trivial]
    nlinarith
  set c := 1 - α * μ with hcdef
  set s := α / (2 * c) with hs
  have hs0 : 0 < s := div_pos hα (by linarith)
  have hsl : (L - μ) * s ≤ 1 := by
    rw [hs, mul_div_assoc', div_le_one (by linarith)]
    nlinarith
  have hco := sgt3_cocoercive H D (L - μ) hlb hub xstar x s
  set d := x - xstar
  set e := D x - D xstar with he
  have hkey : s * ‖e‖ ^ 2 ≤ inner ℝ e d := by
    have : s * ‖e‖ ^ 2 ≤ (2 * s - (L - μ) * s ^ 2) * ‖e‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith
    linarith
  have hrep : x - α • G x - xstar = c • d - α • e := by
    simp only [he, hD, hG0, hcdef, d]
    module
  have hsq : ‖x - α • G x - xstar‖ ^ 2 ≤ (c * ‖d‖) ^ 2 := by
    rw [hrep, norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      real_inner_comm e d]
    simp only [Real.norm_eq_abs, conj_trivial, abs_of_pos hα, abs_of_pos hc]
    have h2 : α * α * ‖e‖ ^ 2 = 2 * c * α * (s * ‖e‖ ^ 2) := by
      rw [hs]; field_simp
    have h3 : 0 ≤ c * α := by positivity
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

theorem solution {n p : ℕ} (hn : 0 < n) (f : Fin n → StochGradTrack.Const.E p → ℝ)
    (gradf : Fin n → StochGradTrack.Const.E p → StochGradTrack.Const.E p) (μ L : ℝ)
    (h2 : StochGradTrack.Const.Assumption2 f gradf μ L) (xstar : StochGradTrack.Const.E p)
    (hopt : StochGradTrack.Const.IsMinimizer f xstar) (α : ℝ) (hα : 0 < α)
    (hαμL : α < 2 / (μ + L)) :
    ∀ x : StochGradTrack.Const.E p,
      ‖x - α • StochGradTrack.Const.gradAvg gradf x - xstar‖ ≤ (1 - α * μ) * ‖x - xstar‖ := by
  intro x
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hμ := h2.mu_pos
  have hμL : μ ≤ L := by
    set v : E p := EuclideanSpace.single ⟨0, h2.dim_pos⟩ 1
    have hv : ‖v‖ = 1 := by simp [v]
    have i0 : Fin n := ⟨0, hn⟩
    have a := h2.strongly_monotone i0 v 0
    have b := h2.lipschitz i0 v 0
    have c := real_inner_le_norm (gradf i0 v - gradf i0 0) (v - 0)
    simp only [sub_zero, hv] at a b c
    nlinarith
  have hsum : 0 < μ + L := by linarith
  have hαμL' : α * (μ + L) < 2 := by rwa [lt_div_iff₀ hsum] at hαμL
  have hc : 0 < 1 - α * μ := by nlinarith
  refine sgt3_contract (fun z => (∑ i, f i z) / n) (gradAvg gradf) ?_ μ L ?_ ?_ xstar
    (fun z => hopt z) α hα hc hαμL'.le x
  · intro z
    rw [hasGradientAt_iff_hasFDerivAt]
    have := (HasFDerivAt.sum (u := Finset.univ)
      fun i _ => (h2.hasGrad i z).hasFDerivAt).const_smul ((n : ℝ)⁻¹)
    have e1 : (fun z => (∑ i, f i z) / (n : ℝ)) = (n : ℝ)⁻¹ • ∑ i, f i := by
      funext w
      simp [div_eq_inv_mul, Finset.sum_apply]
    have e2 : InnerProductSpace.toDual ℝ (E p) (gradAvg gradf z)
        = (n : ℝ)⁻¹ • ∑ i, InnerProductSpace.toDual ℝ (E p) (gradf i z) := by
      ext w
      simp [gradAvg]
    rw [e1, e2]
    exact this
  · intro y y'
    have hs : gradAvg gradf y - gradAvg gradf y' = (n : ℝ)⁻¹ • ∑ i, (gradf i y - gradf i y') := by
      simp only [gradAvg, Finset.sum_sub_distrib, smul_sub]
    rw [hs, inner_smul_left, sum_inner]
    have : ∑ i : Fin n, μ * ‖y - y'‖ ^ 2 ≤ ∑ i, inner ℝ (gradf i y - gradf i y') (y - y') :=
      Finset.sum_le_sum fun i _ => h2.strongly_monotone i y y'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    simp only [conj_trivial]
    rw [le_inv_mul_iff₀ hn']
    linarith
  · intro y y'
    have hs : gradAvg gradf y - gradAvg gradf y' = (n : ℝ)⁻¹ • ∑ i, (gradf i y - gradf i y') := by
      simp only [gradAvg, Finset.sum_sub_distrib, smul_sub]
    rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn'), inv_mul_le_iff₀ hn']
    calc ‖∑ i, (gradf i y - gradf i y')‖ ≤ ∑ i, ‖gradf i y - gradf i y'‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n, L * ‖y - y'‖ := Finset.sum_le_sum fun i _ => h2.lipschitz i y y'
      _ = n * (L * ‖y - y'‖) := by simp
