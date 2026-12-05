-- Prove2me | solution 1 for VRAccelCLT.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T15:38:03.915328+00:00
-- url     : https://prove2.me/submissions/45b8bba9-d796-4915-88bb-8e18cf06d575

import Mathlib
import Definitions.hex_20.hex_3b.Def_VRAccelCLT_SmoothStronglyConvex
import Definitions.hex_a1.hex_50.Def_VRAccelCLT_IsVRNoise
import Definitions.hex_72.hex_8a.Def_VRAccelCLT_IsAlg2Run
import Definitions.hex_a8.hex_6c.Def_VRAccelCLT_batchSize
import Theorems.hex_04.hex_94.Thm_VRAccelCLT_lemma_2

open MeasureTheory VRAccelCLT

section Prop2Helpers

private lemma hasDerivAt_comp_seg_p2 {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcd : ContDiff ℝ 1 f) (x y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • (y - x)))
      (inner ℝ (gradient f (x + t • (y - x))) (y - x)) t := by
  have hdiff : Differentiable ℝ f := hcd.differentiable (by norm_num)
  have hf : HasFDerivAt f (fderiv ℝ f (x + t • (y - x))) (x + t • (y - x)) :=
    (hdiff (x + t • (y - x))).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      (hasDerivAt_id t).smul_const (y - x)
    simpa [one_smul] using h1.const_add x
  have hcomp : HasDerivAt (fun s : ℝ => f (x + s • (y - x)))
      ((fderiv ℝ f (x + t • (y - x))) (y - x)) t :=
    hf.comp_hasDerivAt t hline
  have hgrad : (fderiv ℝ f (x + t • (y - x))) (y - x) =
      inner ℝ (gradient f (x + t • (y - x))) (y - x) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rwa [hgrad] at hcomp

private lemma gradient_continuous_p2 {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {L : ℝ}
    (hL : 0 < L)
    (hlip : ∀ x x' : EuclideanSpace ℝ (Fin m), ‖gradient f x - gradient f x'‖ ≤ L * ‖x - x'‖) :
    Continuous (gradient f) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, le_of_lt hL⟩) fun x x' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact hlip x x'

private lemma gradient_eq_zero_p2 {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {xstar : EuclideanSpace ℝ (Fin m)} (hmin : ∀ z, f xstar ≤ f z) :
    gradient f xstar = 0 := by
  have hloc : IsLocalMin f xstar := Filter.Eventually.of_forall hmin
  have hf0 : fderiv ℝ f xstar = 0 := hloc.fderiv_eq_zero
  simp [gradient, hf0]

private lemma f_sub_eq_integral_grad_p2 {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {L η : ℝ}
    (hA1 : SmoothStronglyConvex f L η) (x y : EuclideanSpace ℝ (Fin m)) :
    f y - f x - inner ℝ (gradient f x) (y - x) =
      ∫ t in (0 : ℝ)..1,
        inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) := by
  rcases hA1 with ⟨hcd, hL, hlip, _, _⟩
  have hcont_g : Continuous (gradient f) := gradient_continuous_p2 hL hlip
  have hcont1 : Continuous (fun t : ℝ => inner ℝ (gradient f (x + t • (y - x))) (y - x)) := by
    have h1 : Continuous (fun t : ℝ => x + t • (y - x)) := by fun_prop
    exact (hcont_g.comp h1).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, inner ℝ (gradient f (x + t • (y - x))) (y - x) = f y - f x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => f (x + s • (y - x)))
      (f' := fun t : ℝ => inner ℝ (gradient f (x + t • (y - x))) (y - x))
      (fun t _ => hasDerivAt_comp_seg_p2 hcd x y t)
      (hcont1.intervalIntegrable 0 1)
    simpa [one_smul, zero_smul] using h
  have hconst : ∫ _t in (0 : ℝ)..1, inner ℝ (gradient f x) (y - x) =
      inner ℝ (gradient f x) (y - x) := by
    simp
  rw [← hftc, ← hconst, ← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)]
  congr 1
  ext t
  rw [inner_sub_left]

private lemma f_sub_le_L_half_p2 {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {L η : ℝ}
    {xstar : EuclideanSpace ℝ (Fin m)}
    (hA1 : SmoothStronglyConvex f L η) (hmin : ∀ z, f xstar ≤ f z)
    (z : EuclideanSpace ℝ (Fin m)) :
    f z - f xstar ≤ L / 2 * ‖z - xstar‖ ^ 2 := by
  have heq := f_sub_eq_integral_grad_p2 hA1 xstar z
  have hinner0 : inner ℝ (gradient f xstar) (z - xstar) = 0 := by
    rw [gradient_eq_zero_p2 hmin, inner_zero_left]
  rcases hA1 with ⟨_, hL, hlip, _, _⟩
  have hcont_g : Continuous (gradient f) := gradient_continuous_p2 hL hlip
  have hcont_lhs : Continuous
      (fun t : ℝ => inner ℝ (gradient f (xstar + t • (z - xstar)) - gradient f xstar) (z - xstar)) := by
    have h1 : Continuous (fun t : ℝ => xstar + t • (z - xstar)) := by fun_prop
    exact ((hcont_g.comp h1).sub continuous_const).inner continuous_const
  have hcont_rhs : Continuous (fun t : ℝ => L * ‖z - xstar‖ ^ 2 * t) := by fun_prop
  have hmono : ∫ t in (0 : ℝ)..1,
        inner ℝ (gradient f (xstar + t • (z - xstar)) - gradient f xstar) (z - xstar) ≤
      ∫ t in (0 : ℝ)..1, L * ‖z - xstar‖ ^ 2 * t := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hcont_lhs.intervalIntegrable 0 1)
      (hcont_rhs.intervalIntegrable 0 1) fun t ht => ?_
    calc inner ℝ (gradient f (xstar + t • (z - xstar)) - gradient f xstar) (z - xstar)
        ≤ ‖gradient f (xstar + t • (z - xstar)) - gradient f xstar‖ * ‖z - xstar‖ :=
          real_inner_le_norm _ _
      _ ≤ (L * ‖(xstar + t • (z - xstar)) - xstar‖) * ‖z - xstar‖ :=
          mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)
      _ = L * ‖z - xstar‖ ^ 2 * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          ring
  have hrhs : ∫ t in (0 : ℝ)..1, L * ‖z - xstar‖ ^ 2 * t = L / 2 * ‖z - xstar‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      rw [integral_id]; norm_num
    rw [h1]; ring
  linarith

private lemma eta_half_le_f_sub_p2 {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {L η : ℝ}
    {xstar : EuclideanSpace ℝ (Fin m)}
    (hA1 : SmoothStronglyConvex f L η) (hmin : ∀ z, f xstar ≤ f z)
    (z : EuclideanSpace ℝ (Fin m)) :
    η / 2 * ‖z - xstar‖ ^ 2 ≤ f z - f xstar := by
  have heq := f_sub_eq_integral_grad_p2 hA1 xstar z
  have hinner0 : inner ℝ (gradient f xstar) (z - xstar) = 0 := by
    rw [gradient_eq_zero_p2 hmin, inner_zero_left]
  rcases hA1 with ⟨_, hL, hlip, _, hsc⟩
  have hcont_g : Continuous (gradient f) := gradient_continuous_p2 hL hlip
  have hcont_rhs : Continuous
      (fun t : ℝ => inner ℝ (gradient f (xstar + t • (z - xstar)) - gradient f xstar) (z - xstar)) := by
    have h1 : Continuous (fun t : ℝ => xstar + t • (z - xstar)) := by fun_prop
    exact ((hcont_g.comp h1).sub continuous_const).inner continuous_const
  have hcont_lhs : Continuous (fun t : ℝ => η * ‖z - xstar‖ ^ 2 * t) := by fun_prop
  have hmono : ∫ t in (0 : ℝ)..1, η * ‖z - xstar‖ ^ 2 * t ≤
      ∫ t in (0 : ℝ)..1,
        inner ℝ (gradient f (xstar + t • (z - xstar)) - gradient f xstar) (z - xstar) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hcont_lhs.intervalIntegrable 0 1)
      (hcont_rhs.intervalIntegrable 0 1) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have h := hsc (xstar + t • (z - xstar)) xstar
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        inner_smul_right] at h
      have h' : t * (η * ‖z - xstar‖ ^ 2 * t) ≤
          t * inner ℝ (gradient f (xstar + t • (z - xstar)) - gradient f xstar) (z - xstar) := by
        linarith [show η * (t * ‖z - xstar‖) ^ 2 = t * (η * ‖z - xstar‖ ^ 2 * t) by ring]
      exact le_of_mul_le_mul_left h' ht_pos
  have hlhs : ∫ t in (0 : ℝ)..1, η * ‖z - xstar‖ ^ 2 * t = η / 2 * ‖z - xstar‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      rw [integral_id]; norm_num
    rw [h1]; ring
  linarith

private lemma eta_le_L_p2 {m : ℕ} (hm : 0 < m) {f : EuclideanSpace ℝ (Fin m) → ℝ} {L η : ℝ}
    (hA1 : SmoothStronglyConvex f L η) : η ≤ L := by
  rcases hA1 with ⟨_, _, hlip, _, hsc⟩
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 := hsc e 0
  have h2 := hlip e 0
  simp only [sub_zero, he, one_pow, mul_one] at h1 h2
  have h3 : inner ℝ (gradient f e - gradient f 0) e ≤ ‖gradient f e - gradient f 0‖ * ‖e‖ :=
    real_inner_le_norm _ _
  rw [he, mul_one] at h3
  linarith

end Prop2Helpers

theorem solution {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (L η ν α γ β ρ₂ : ℝ) (x0 xstar : EuclideanSpace ℝ (Fin m))
    (w x y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hA1 : SmoothStronglyConvex f L η) (hmin : ∀ z, f xstar ≤ f z)
    (hw : IsVRNoise μ ℱ w ν (batchSize ρ₂))
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hγ : γ = Real.sqrt (α * η)) (hβ : β = (1 - γ) / (1 + γ))
    (hρ : 1 - γ < ρ₂) (hρ1 : ρ₂ < 1)
    (hrun : IsAlg2Run f α β x0 w x y) :
    (∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (f (y k ω) - f xstar) ∂μ ≤
        ENNReal.ofReal (ρ₂ ^ k * ((η + L) / 2 * ‖x0 - xstar‖ ^ 2 +
          ρ₂ * ν ^ 2 / (ρ₂ - (1 - γ)) * (α + (1 - γ) * γ / (2 * η))))) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (‖x k ω - xstar‖ ^ 2) ∂μ ≤ ENNReal.ofReal (c * ρ₂ ^ k) := by
  by_cases hm : m = 0
  · subst hm
    constructor
    · intro k
      have h0 : ∀ ω, f (y k ω) - f xstar = 0 := by
        intro ω; rw [Subsingleton.elim (y k ω) xstar, sub_self]
      simp [h0]
    · refine ⟨1, by norm_num, fun k => ?_⟩
      have h0 : ∀ ω, ‖x k ω - xstar‖ ^ 2 = 0 := by
        intro ω; rw [Subsingleton.elim (x k ω) xstar, sub_self, norm_zero, zero_pow (by norm_num)]
      simp [h0]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hηL : η ≤ L := eta_le_L_p2 hm_pos hA1
  have hA1_copy := hA1
  rcases hA1 with ⟨hcd, hL, hlip, hη, hsc⟩
  have hν : 0 < ν := hw.1
  have hαη_pos : 0 < α * η := mul_pos hα hη
  have hαL_le : α * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hαL (le_of_lt hL)
    rwa [one_div_mul_cancel (ne_of_gt hL)] at this
  have hαη_le : α * η ≤ 1 := by nlinarith
  have hγ_pos : 0 < γ := by rw [hγ]; exact Real.sqrt_pos.mpr hαη_pos
  have hγ_le : γ ≤ 1 := by
    rw [hγ]
    calc Real.sqrt (α * η) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hαη_le
      _ = 1 := Real.sqrt_one
  have h1mγ : 0 ≤ 1 - γ := by linarith
  have h1pγ : 0 < 1 + γ := by linarith
  have hβ_nonneg : 0 ≤ β := by rw [hβ]; exact div_nonneg h1mγ (le_of_lt h1pγ)
  have hρ_pos : 0 < ρ₂ := by linarith
  have hρ_sub_pos : 0 < ρ₂ - (1 - γ) := by linarith
  have hcoeff_pos : 0 < α + (1 - γ) * γ / (2 * η) := by
    have : 0 ≤ (1 - γ) * γ / (2 * η) := by positivity
    linarith
  -- Batch size positivity and upper bound on reciprocal
  have hN_pos : ∀ k : ℕ, 0 < batchSize ρ₂ k := by
    intro k
    unfold batchSize
    exact Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hρ_pos _)
  have hN_inv_le : ∀ k : ℕ, 1 / (batchSize ρ₂ k : ℝ) ≤ ρ₂ ^ (k + 1) := by
    intro k
    have hceil : ρ₂ ^ (-((k : ℝ) + 1)) ≤ (batchSize ρ₂ k : ℝ) :=
      Nat.le_ceil _
    have hpow : ρ₂ ^ (-((k : ℝ) + 1)) = (ρ₂ ^ (k + 1))⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hρ_pos)]
      have hcast : ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, Real.rpow_natCast]
    rw [hpow] at hceil
    have hpos1 : 0 < (ρ₂ ^ (k + 1))⁻¹ := inv_pos.mpr (pow_pos hρ_pos _)
    rw [one_div]
    calc (batchSize ρ₂ k : ℝ)⁻¹ ≤ ((ρ₂ ^ (k + 1))⁻¹)⁻¹ :=
          inv_anti₀ hpos1 hceil
      _ = ρ₂ ^ (k + 1) := inv_inv _
  -- Define constant M
  let M : ℝ := (η + L) / 2 * ‖x0 - xstar‖ ^ 2 +
    ρ₂ * ν ^ 2 / (ρ₂ - (1 - γ)) * (α + (1 - γ) * γ / (2 * η))
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ (η + L) / 2 * ‖x0 - xstar‖ ^ 2 := by positivity
    have h2 : 0 < ρ₂ * ν ^ 2 / (ρ₂ - (1 - γ)) * (α + (1 - γ) * γ / (2 * η)) := by positivity
    dsimp [M]
    linarith
  -- First conjunct: geometric rate for E[f(y_k) - f(xstar)]
  have hrate_f : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (f (y k ω) - f xstar) ∂μ ≤ ENNReal.ofReal (ρ₂ ^ k * M) := by
    intro k
    rcases k with _ | k'
    · -- k = 0
      have hy0 : ∀ ω, y 0 ω = x0 := hrun.2.1
      simp only [hy0, pow_zero, one_mul, lintegral_const, measure_univ, mul_one]
      apply ENNReal.ofReal_le_ofReal
      have hup := f_sub_le_L_half_p2 hA1_copy hmin x0
      have h2 : 0 ≤ ρ₂ * ν ^ 2 / (ρ₂ - (1 - γ)) * (α + (1 - γ) * γ / (2 * η)) := by positivity
      have h3 : L / 2 * ‖x0 - xstar‖ ^ 2 ≤ (η + L) / 2 * ‖x0 - xstar‖ ^ 2 := by
        have : 0 ≤ η / 2 * ‖x0 - xstar‖ ^ 2 := by positivity
        linarith
      dsimp [M]
      linarith
    · -- k = k' + 1 ≥ 1
      let k := k' + 1
      have hlem := VRAccelCLT.lemma_2 μ ℱ f L η ν α γ β x0 xstar (batchSize ρ₂) hN_pos w x y
        hA1_copy hmin hw hα hαL hγ hβ hrun k (Nat.succ_pos k')
      refine le_trans hlem (ENNReal.ofReal_le_ofReal ?_)
      -- Bound (1 - γ)^k ≤ ρ₂^k
      have hpow_le : (1 - γ) ^ k ≤ ρ₂ ^ k :=
        pow_le_pow_left₀ h1mγ (le_of_lt hρ) k
      -- Bound the sum ∑_{i=0}^{k-1} (1-γ)^i / N_{k-1-i} ≤ ρ₂^k * ρ₂ / (ρ₂ - (1-γ))
      have hsum_le : ∑ i ∈ Finset.range k, (1 - γ) ^ i / (batchSize ρ₂ (k - 1 - i) : ℝ) ≤
          ρ₂ ^ k * (ρ₂ / (ρ₂ - (1 - γ))) := by
        have hstep1 : ∑ i ∈ Finset.range k, (1 - γ) ^ i / (batchSize ρ₂ (k - 1 - i) : ℝ) ≤
            ∑ i ∈ Finset.range k, (1 - γ) ^ i * ρ₂ ^ (k - i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi_lt : i < k := Finset.mem_range.mp hi
          have hidx : k - 1 - i + 1 = k - i := by omega
          have hinv := hN_inv_le (k - 1 - i)
          rw [hidx] at hinv
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left hinv (pow_nonneg h1mγ i)
        have hstep2 : ∑ i ∈ Finset.range k, (1 - γ) ^ i * ρ₂ ^ (k - i) =
            ρ₂ ^ k * ∑ i ∈ Finset.range k, ((1 - γ) / ρ₂) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_le : i ≤ k := le_of_lt (Finset.mem_range.mp hi)
          rw [div_pow]
          have hρi_ne : ρ₂ ^ i ≠ 0 := pow_ne_zero i (ne_of_gt hρ_pos)
          have hsplit : ρ₂ ^ k = ρ₂ ^ i * ρ₂ ^ (k - i) := by
            rw [← pow_add, Nat.add_sub_of_le hi_le]
          rw [hsplit]
          field_simp [hρi_ne]
        let r : ℝ := (1 - γ) / ρ₂
        have hr_nonneg : 0 ≤ r := div_nonneg h1mγ (le_of_lt hρ_pos)
        have hr_lt : r < 1 := (div_lt_one hρ_pos).mpr hρ
        have hgeom : ∑ i ∈ Finset.range k, r ^ i ≤ ρ₂ / (ρ₂ - (1 - γ)) := by
          rw [geom_sum_eq (ne_of_lt hr_lt)]
          have h1mr_pos : 0 < 1 - r := by linarith
          have hrk_nonneg : 0 ≤ r ^ k := pow_nonneg hr_nonneg k
          have hnum : (r ^ k - 1) / (r - 1) = (1 - r ^ k) / (1 - r) := by
            field_simp [ne_of_lt (sub_neg.mpr hr_lt), ne_of_gt h1mr_pos]; ring
          rw [hnum]
          have hle1 : (1 - r ^ k) / (1 - r) ≤ 1 / (1 - r) :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mr_pos)
          have heq1 : 1 / (1 - r) = ρ₂ / (ρ₂ - (1 - γ)) := by
            dsimp [r]
            field_simp [ne_of_gt hρ_pos, ne_of_gt hρ_sub_pos]
          linarith
        calc ∑ i ∈ Finset.range k, (1 - γ) ^ i / (batchSize ρ₂ (k - 1 - i) : ℝ)
            ≤ ∑ i ∈ Finset.range k, (1 - γ) ^ i * ρ₂ ^ (k - i) := hstep1
          _ = ρ₂ ^ k * ∑ i ∈ Finset.range k, ((1 - γ) / ρ₂) ^ i := hstep2
          _ ≤ ρ₂ ^ k * (ρ₂ / (ρ₂ - (1 - γ))) :=
            mul_le_mul_of_nonneg_left hgeom (pow_nonneg (le_of_lt hρ_pos) k)
      have hterm1 : (η + L) * (1 - γ) ^ k / 2 * ‖x0 - xstar‖ ^ 2 ≤
          ρ₂ ^ k * ((η + L) / 2 * ‖x0 - xstar‖ ^ 2) := by
        have hnonneg : 0 ≤ (η + L) / 2 * ‖x0 - xstar‖ ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right hpow_le hnonneg
        linarith
      have hterm2 : ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) *
          ∑ i ∈ Finset.range k, (1 - γ) ^ i / (batchSize ρ₂ (k - 1 - i) : ℝ) ≤
          ρ₂ ^ k * (ρ₂ * ν ^ 2 / (ρ₂ - (1 - γ)) * (α + (1 - γ) * γ / (2 * η))) := by
        have hnonneg : 0 ≤ ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) := by positivity
        have h := mul_le_mul_of_nonneg_left hsum_le hnonneg
        linarith [show ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) * (ρ₂ ^ k * (ρ₂ / (ρ₂ - (1 - γ)))) =
            ρ₂ ^ k * (ρ₂ * ν ^ 2 / (ρ₂ - (1 - γ)) * (α + (1 - γ) * γ / (2 * η))) by ring]
      dsimp [M]
      linarith
  -- Second conjunct: geometric rate for E[‖x_k - xstar‖^2]
  refine ⟨hrate_f, ?_⟩
  -- Measurability of y_k (needed for additivity of lintegral)
  have hcont_g : Continuous (gradient f) := gradient_continuous_p2 hL hlip
  have hxy_meas : ∀ k : ℕ, Measurable (x k) ∧ Measurable (y k) := by
    intro k
    induction k with
    | zero =>
      have hx_eq : x 0 = fun _ => x0 := funext hrun.1
      have hy_eq : y 0 = fun _ => x0 := funext hrun.2.1
      rw [hx_eq, hy_eq]
      exact ⟨measurable_const, measurable_const⟩
    | succ k ih =>
      have hw_m : Measurable (w k) := ((hw.2 k).1.mono (ℱ.le (k + 1))).measurable
      have hy1_eq : y (k + 1) = fun ω => x k ω - α • (gradient f (x k ω) + w k ω) :=
        funext fun ω => (hrun.2.2 k ω).1
      have hy1_m : Measurable (y (k + 1)) := by
        rw [hy1_eq]
        exact ih.1.sub (((hcont_g.measurable.comp ih.1).add hw_m).const_smul α)
      have hx1_eq : x (k + 1) = fun ω => y (k + 1) ω + β • (y (k + 1) ω - y k ω) :=
        funext fun ω => (hrun.2.2 k ω).2
      have hx1_m : Measurable (x (k + 1)) := by
        rw [hx1_eq]
        exact hy1_m.add ((hy1_m.sub ih.2).const_smul β)
      exact ⟨hx1_m, hy1_m⟩
  -- Bound on E[‖y_k - xstar‖^2] from strong convexity
  have hrate_y : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (‖y k ω - xstar‖ ^ 2) ∂μ ≤ ENNReal.ofReal ((2 / η) * M * ρ₂ ^ k) := by
    intro k
    have hpw : ∀ ω, ENNReal.ofReal (‖y k ω - xstar‖ ^ 2) ≤
        ENNReal.ofReal (2 / η) * ENNReal.ofReal (f (y k ω) - f xstar) := by
      intro ω
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hsc_y := eta_half_le_f_sub_p2 hA1_copy hmin (y k ω)
      have h1 := mul_le_mul_of_nonneg_left hsc_y (by positivity : (0 : ℝ) ≤ 2 / η)
      have h2 : (2 / η) * (η / 2 * ‖y k ω - xstar‖ ^ 2) = ‖y k ω - xstar‖ ^ 2 := by
        field_simp [ne_of_gt hη]
      linarith
    calc ∫⁻ ω, ENNReal.ofReal (‖y k ω - xstar‖ ^ 2) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (2 / η) * ENNReal.ofReal (f (y k ω) - f xstar) ∂μ :=
          lintegral_mono hpw
      _ = ENNReal.ofReal (2 / η) * ∫⁻ ω, ENNReal.ofReal (f (y k ω) - f xstar) ∂μ :=
          lintegral_const_mul _ (by
            have hcont_f : Continuous f := hcd.continuous
            exact ENNReal.measurable_ofReal.comp
              ((hcont_f.measurable.comp (hxy_meas k).2).sub measurable_const))
      _ ≤ ENNReal.ofReal (2 / η) * ENNReal.ofReal (ρ₂ ^ k * M) := by
          gcongr
          exact hrate_f k
      _ = ENNReal.ofReal ((2 / η) * M * ρ₂ ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  -- Choose constant c
  let c : ℝ := (2 / η) * M * (2 * (1 + β) ^ 2 + 2 * β ^ 2 / ρ₂)
  have hc_pos : 0 < c := by
    have hfactor : 0 < 2 * (1 + β) ^ 2 + 2 * β ^ 2 / ρ₂ := by
      have h1 : 0 < 2 * (1 + β) ^ 2 := by positivity
      have h2 : 0 ≤ 2 * β ^ 2 / ρ₂ := by positivity
      linarith
    positivity
  refine ⟨c, hc_pos, fun k => ?_⟩
  rcases k with _ | k'
  · -- k = 0: x 0 = y 0
    have heq : ∀ ω, x 0 ω = y 0 ω := fun ω => by rw [hrun.1 ω, hrun.2.1 ω]
    simp only [heq]
    refine le_trans (hrate_y 0) (ENNReal.ofReal_le_ofReal ?_)
    simp only [pow_zero, mul_one]
    have hge1 : 1 ≤ 2 * (1 + β) ^ 2 + 2 * β ^ 2 / ρ₂ := by
      have h1 : 1 ≤ (1 + β) ^ 2 := by nlinarith
      have h2 : 0 ≤ 2 * β ^ 2 / ρ₂ := by positivity
      linarith
    have h2M : 0 ≤ (2 / η) * M := by positivity
    dsimp [c]
    nlinarith
  · -- k = k' + 1
    have hpw : ∀ ω, ENNReal.ofReal (‖x (k' + 1) ω - xstar‖ ^ 2) ≤
        ENNReal.ofReal (2 * (1 + β) ^ 2) * ENNReal.ofReal (‖y (k' + 1) ω - xstar‖ ^ 2) +
        ENNReal.ofReal (2 * β ^ 2) * ENNReal.ofReal (‖y k' ω - xstar‖ ^ 2) := by
      intro ω
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hx_eq : x (k' + 1) ω - xstar =
          (1 + β) • (y (k' + 1) ω - xstar) - β • (y k' ω - xstar) := by
        rw [(hrun.2.2 k' ω).2, add_smul, one_smul, smul_sub, smul_sub, smul_sub]
        abel
      have htri : ‖x (k' + 1) ω - xstar‖ ≤
          (1 + β) * ‖y (k' + 1) ω - xstar‖ + β * ‖y k' ω - xstar‖ := by
        rw [hx_eq]
        calc ‖(1 + β) • (y (k' + 1) ω - xstar) - β • (y k' ω - xstar)‖
            ≤ ‖(1 + β) • (y (k' + 1) ω - xstar)‖ + ‖β • (y k' ω - xstar)‖ := norm_sub_le _ _
          _ = (1 + β) * ‖y (k' + 1) ω - xstar‖ + β * ‖y k' ω - xstar‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith), abs_of_nonneg hβ_nonneg]
      have hsq : ‖x (k' + 1) ω - xstar‖ ^ 2 ≤
          ((1 + β) * ‖y (k' + 1) ω - xstar‖ + β * ‖y k' ω - xstar‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg ((1 + β) * ‖y (k' + 1) ω - xstar‖ - β * ‖y k' ω - xstar‖)]
    have hm1 : Measurable (fun ω => ENNReal.ofReal (‖y (k' + 1) ω - xstar‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((((hxy_meas (k' + 1)).2.sub measurable_const).norm).pow_const 2)
    have hm2 : Measurable (fun ω => ENNReal.ofReal (‖y k' ω - xstar‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((((hxy_meas k').2.sub measurable_const).norm).pow_const 2)
    calc ∫⁻ ω, ENNReal.ofReal (‖x (k' + 1) ω - xstar‖ ^ 2) ∂μ
        ≤ ∫⁻ ω, (ENNReal.ofReal (2 * (1 + β) ^ 2) * ENNReal.ofReal (‖y (k' + 1) ω - xstar‖ ^ 2) +
            ENNReal.ofReal (2 * β ^ 2) * ENNReal.ofReal (‖y k' ω - xstar‖ ^ 2)) ∂μ :=
          lintegral_mono hpw
      _ = ∫⁻ ω, ENNReal.ofReal (2 * (1 + β) ^ 2) * ENNReal.ofReal (‖y (k' + 1) ω - xstar‖ ^ 2) ∂μ +
          ∫⁻ ω, ENNReal.ofReal (2 * β ^ 2) * ENNReal.ofReal (‖y k' ω - xstar‖ ^ 2) ∂μ :=
          lintegral_add_left (measurable_const.mul hm1) _
      _ = ENNReal.ofReal (2 * (1 + β) ^ 2) * ∫⁻ ω, ENNReal.ofReal (‖y (k' + 1) ω - xstar‖ ^ 2) ∂μ +
          ENNReal.ofReal (2 * β ^ 2) * ∫⁻ ω, ENNReal.ofReal (‖y k' ω - xstar‖ ^ 2) ∂μ := by
          rw [lintegral_const_mul _ hm1, lintegral_const_mul _ hm2]
      _ ≤ ENNReal.ofReal (2 * (1 + β) ^ 2) * ENNReal.ofReal ((2 / η) * M * ρ₂ ^ (k' + 1)) +
          ENNReal.ofReal (2 * β ^ 2) * ENNReal.ofReal ((2 / η) * M * ρ₂ ^ k') := by
          gcongr
          · exact hrate_y (k' + 1)
          · exact hrate_y k'
      _ = ENNReal.ofReal (c * ρ₂ ^ (k' + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp [c]
          rw [pow_succ]
          field_simp [ne_of_gt hρ_pos]
          ring
