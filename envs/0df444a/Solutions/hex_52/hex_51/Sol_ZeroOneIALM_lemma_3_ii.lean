-- Prove2me | solution 1 for ZeroOneIALM.lemma_3_ii
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T14:20:29.100749+00:00
-- url     : https://prove2.me/submissions/7c02357c-22a0-4528-ba4b-7f06529a8560

import Mathlib
import Definitions.hex_be.hex_47.Def_ZeroOneIALM_LocalMinimizer
import Definitions.hex_58.hex_73.Def_ZeroOneIALM_PStationary

namespace ZOAux

open ZeroOneIALM

lemma zeta_zero {α r ζ : ℝ} (hα : 0 < α) (hr : 0 < r)
    (h : ∀ t : ℝ, |t| < r → 0 ≤ t ^ 2 / (2 * α) - t * ζ) : ζ = 0 := by
  have h2α : (0 : ℝ) < 2 * α := by linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hm : 0 < min (r / 2) (α * (-ζ)) := lt_min (by linarith) (mul_pos hα (by linarith))
    have h1 := h (-(min (r / 2) (α * (-ζ)))) (by
      rw [abs_neg, abs_of_pos hm]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h2 : min (r / 2) (α * (-ζ)) ≤ α * (-ζ) := min_le_right _ _
    generalize min (r / 2) (α * (-ζ)) = s at hm h1 h2
    have h3 : (-s) * ζ * (2 * α) ≤ (-s) ^ 2 := (le_div_iff₀ h2α).mp (sub_nonneg.mp h1)
    nlinarith [mul_pos (mul_pos hm hα) (neg_pos.mpr hneg), mul_le_mul_of_nonneg_left h2 hm.le]
  · have hm : 0 < min (r / 2) (α * ζ) := lt_min (by linarith) (mul_pos hα hpos)
    have h1 := h (min (r / 2) (α * ζ)) (by
      rw [abs_of_pos hm]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h2 : min (r / 2) (α * ζ) ≤ α * ζ := min_le_right _ _
    generalize min (r / 2) (α * ζ) = s at hm h1 h2
    have h3 : s * ζ * (2 * α) ≤ s ^ 2 := (le_div_iff₀ h2α).mp (sub_nonneg.mp h1)
    nlinarith [mul_pos (mul_pos hm hα) hpos, mul_le_mul_of_nonneg_left h2 hm.le]

lemma zeta_nonneg {α ζ : ℝ} (hα : 0 < α)
    (h : ∀ t : ℝ, t < 0 → 0 ≤ t ^ 2 / (2 * α) - t * ζ) : 0 ≤ ζ := by
  have h2α : (0 : ℝ) < 2 * α := by linarith
  by_contra hne
  push_neg at hne
  have h1 := h (α * ζ) (mul_neg_of_pos_of_neg hα hne)
  have h3 : (α * ζ) * ζ * (2 * α) ≤ (α * ζ) ^ 2 := (le_div_iff₀ h2α).mp (sub_nonneg.mp h1)
  nlinarith [mul_pos (mul_pos hα hα) (mul_pos_of_neg_of_neg hne hne)]

lemma coord_facts {lam α a ζ : ℝ} (hα : 0 < α)
    (hC : ∀ t : ℝ, lam * zeroOneLoss a ≤ lam * zeroOneLoss (a + t) + t ^ 2 / (2 * α) - t * ζ) :
    (a ≠ 0 → ζ = 0) ∧ (a = 0 → 0 ≤ ζ) := by
  constructor
  · intro ha
    apply zeta_zero hα (abs_pos.mpr ha)
    intro t ht
    have h1 := hC t
    have e : zeroOneLoss (a + t) = zeroOneLoss a := by
      unfold zeroOneLoss
      rcases lt_or_gt_of_ne ha with h | h
      · rw [abs_of_neg h] at ht
        have h2 := (abs_lt.mp ht).2
        rw [if_neg (not_lt.mpr (by linarith)), if_neg (not_lt.mpr h.le)]
      · rw [abs_of_pos h] at ht
        have h2 := (abs_lt.mp ht).1
        rw [if_pos (by linarith), if_pos h]
    rw [e] at h1
    linarith
  · intro ha
    apply zeta_nonneg hα
    intro t ht
    have h1 := hC t
    have e : zeroOneLoss (a + t) = zeroOneLoss a := by
      unfold zeroOneLoss
      rw [ha, zero_add, if_neg (not_lt.mpr ht.le), if_neg (lt_irrefl 0)]
    rw [e] at h1
    linarith

lemma coord_final {lam a ζ δ x : ℝ} (hlam : 0 < lam) (h1 : a ≠ 0 → ζ = 0) (h2 : a = 0 → 0 ≤ ζ)
    (hδa : 0 < a → δ ≤ a) (hδζ : δ * |ζ| ≤ lam) (hx : |x - a| < δ) :
    lam * (zeroOneLoss a - zeroOneLoss x) + ζ * (x - a) ≤ 0 := by
  have hx' := abs_lt.mp hx
  unfold zeroOneLoss
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [h1 ha.ne, if_neg (not_lt.mpr ha.le)]
    split_ifs <;> nlinarith
  · have hζ := h2 ha
    rw [abs_of_nonneg hζ] at hδζ
    rw [ha] at hx' ⊢
    rw [if_neg (lt_irrefl _)]
    simp only [sub_zero] at hx' ⊢
    split_ifs with hxp
    · have h3 : ζ * x ≤ δ * ζ := by nlinarith [hx'.2]
      nlinarith
    · have h3 : ζ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hζ (not_lt.mp hxp)
      nlinarith
  · have h3 := hδa ha
    rw [h1 ha.ne', if_pos ha, if_pos (by linarith [hx'.1])]
    simp

lemma exists_pos_le {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    refine ⟨min δ (c a), lt_min hδ (hc a), ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

lemma grad_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hdiff : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f) (x y : E) :
    f x + inner ℝ (gradient f x) (y - x) ≤ f y := by
  have hg : ConvexOn ℝ Set.univ (f ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)) := by
    have h := hconv.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E)
    simpa using h
  have hgv : inner ℝ (gradient f x) (y - x) = fderiv ℝ f x (y - x) := by
    unfold gradient
    exact InnerProductSpace.toDual_symm_apply
  have hd : HasDerivAt (f ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E))
      (fderiv ℝ f x (y - x)) (0 : ℝ) := by
    have h1 : HasFDerivAt f (fderiv ℝ f x)
        ((AffineMap.lineMap x y : ℝ →ᵃ[ℝ] E) (0 : ℝ)) := by
      rw [AffineMap.lineMap_apply_zero]
      exact (hdiff x).hasFDerivAt
    have h2 : HasDerivAt (AffineMap.lineMap x y : ℝ → E) (y - x) 0 :=
      AffineMap.hasDerivAt_lineMap
    exact h1.comp_hasDerivAt (0 : ℝ) h2
  have h := hg.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
  rw [slope_def_field] at h
  simp at h
  rw [hgv, map_sub]
  linarith

end ZOAux

open ZeroOneIALM

theorem solution {p n : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    {A : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hlam : 0 < lam) (hdiff : Differentiable ℝ f) (hconv : ConvexOn ℝ Set.univ f)
    {wstar : EuclideanSpace ℝ (Fin p)} {ustar : EuclideanSpace ℝ (Fin n)}
    (hstat : IsPStationaryPoint f A b lam wstar ustar) :
    IsLocalMinimizer f A b lam wstar ustar := by
  obtain ⟨z, α, hα, hgrad, hprox, hfeas⟩ := hstat
  have hu : A wstar + b = ustar := sub_eq_zero.mp hfeas
  unfold proxVec GenNewtonSubgrad.ProxReg.prox at hprox
  rw [Set.mem_setOf_eq] at hprox
  have hP : ∀ e : EuclideanSpace ℝ (Fin n), lam * posCount ustar ≤
      lam * posCount (ustar + e) + ‖e‖ ^ 2 / (2 * α) - inner ℝ e z := by
    intro e
    have h := hprox (ustar + e)
    beta_reduce at h
    have h' : lam * posCount ustar + ‖ustar - (ustar + α • z)‖ ^ 2 / (2 * α) ≤
        lam * posCount (ustar + e) + ‖ustar + e - (ustar + α • z)‖ ^ 2 / (2 * α) := by
      exact_mod_cast h
    have e1 : ustar - (ustar + α • z) = -(α • z) := by abel
    have e2 : ustar + e - (ustar + α • z) = e - α • z := by abel
    rw [e1, e2, norm_neg, norm_sub_sq_real, inner_smul_right] at h'
    have e3 : (‖e‖ ^ 2 - 2 * (α * inner ℝ e z) + ‖α • z‖ ^ 2) / (2 * α) =
        ‖e‖ ^ 2 / (2 * α) - inner ℝ e z + ‖α • z‖ ^ 2 / (2 * α) := by
      field_simp
    rw [e3] at h'
    linarith
  have hC : ∀ (i : Fin n) (t : ℝ), lam * zeroOneLoss (ustar i) ≤
      lam * zeroOneLoss (ustar i + t) + t ^ 2 / (2 * α) - t * z i := by
    intro i t
    have h := hP (EuclideanSpace.single i t)
    have e1 : posCount (ustar + EuclideanSpace.single i t) - posCount ustar =
        zeroOneLoss (ustar i + t) - zeroOneLoss (ustar i) := by
      unfold posCount
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have e2 : ‖EuclideanSpace.single i t‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_single, Real.norm_eq_abs, sq_abs]
    have e3 : inner ℝ (EuclideanSpace.single i t) z = t * z i := by
      simp [EuclideanSpace.inner_single_left]
    rw [e2, e3] at h
    have e1' : lam * posCount (ustar + EuclideanSpace.single i t) =
        lam * posCount ustar + lam * zeroOneLoss (ustar i + t) - lam * zeroOneLoss (ustar i) := by
      have h4 := congrArg (fun r => lam * r) e1
      simp only [mul_sub] at h4
      linarith
    linarith
  have facts := fun i => ZOAux.coord_facts (lam := lam) hα (hC i)
  obtain ⟨δ1, hδ1, hδ1a⟩ := ZOAux.exists_pos_le (Finset.univ : Finset (Fin n))
    (fun i => if 0 < ustar i then ustar i else 1) (fun i => by
      show 0 < (if 0 < ustar i then ustar i else 1)
      split_ifs with h
      · exact h
      · exact one_pos)
  obtain ⟨δ2, hδ2, hδ2a⟩ := ZOAux.exists_pos_le (Finset.univ : Finset (Fin n))
    (fun i => lam / (|z i| + 1)) (fun i => div_pos hlam (by positivity))
  have hδa : ∀ i, 0 < ustar i → min δ1 δ2 ≤ ustar i := by
    intro i hi
    have h := hδ1a i (Finset.mem_univ i)
    simp only [if_pos hi] at h
    exact (min_le_left _ _).trans h
  have hδζ : ∀ i, min δ1 δ2 * |z i| ≤ lam := by
    intro i
    have h := hδ2a i (Finset.mem_univ i)
    have hpos : (0 : ℝ) < |z i| + 1 := by positivity
    have h1 : δ2 * (|z i| + 1) ≤ lam := (le_div_iff₀ hpos).mp h
    have h2 : min δ1 δ2 ≤ δ2 := min_le_right _ _
    have h3 : min δ1 δ2 * |z i| ≤ δ2 * |z i| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    nlinarith
  refine ⟨hu, min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  intro w u hwu hnear
  have hδ : 0 < min δ1 δ2 := lt_min hδ1 hδ2
  have hd : ‖u - ustar‖ < min δ1 δ2 := by
    have h1 : ‖u - ustar‖ ^ 2 < (min δ1 δ2) ^ 2 := by nlinarith [sq_nonneg ‖w - wstar‖]
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le h1
  have hcoord : ∀ i, |u i - ustar i| < min δ1 δ2 := by
    intro i
    have h1 := PiLp.norm_apply_le (u - ustar) i
    have h2 : |u i - ustar i| ≤ ‖u - ustar‖ := by simpa [Real.norm_eq_abs] using h1
    exact lt_of_le_of_lt h2 hd
  have hsum : ∑ i, (lam * (zeroOneLoss (ustar i) - zeroOneLoss (u i)) + z i * (u i - ustar i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ =>
      ZOAux.coord_final hlam (facts i).1 (facts i).2 (hδa i) (hδζ i) (hcoord i)
  have hinner : inner ℝ z (u - ustar) = ∑ i, z i * (u i - ustar i) := by
    simp only [PiLp.inner_apply, PiLp.sub_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]
  have hgi := ZOAux.grad_ineq hdiff hconv wstar w
  have hg : gradient f wstar = -(ContinuousLinearMap.adjoint A z) := eq_neg_of_add_eq_zero_left hgrad
  have hAd : A (w - wstar) = u - ustar := by
    rw [map_sub, ← hwu, ← hu]
    abel
  have hin : inner ℝ (gradient f wstar) (w - wstar) = - inner ℝ z (u - ustar) := by
    rw [hg, inner_neg_left, ContinuousLinearMap.adjoint_inner_left, hAd]
  unfold objective posCount
  have e : ∑ i, (lam * (zeroOneLoss (ustar i) - zeroOneLoss (u i)) + z i * (u i - ustar i)) =
      lam * ∑ i, zeroOneLoss (ustar i) - lam * ∑ i, zeroOneLoss (u i) +
        ∑ i, z i * (u i - ustar i) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  linarith
