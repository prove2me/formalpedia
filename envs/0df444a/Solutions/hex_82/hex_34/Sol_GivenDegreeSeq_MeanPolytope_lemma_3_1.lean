-- Prove2me | solution 1 for GivenDegreeSeq.MeanPolytope.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:47:51.400759+00:00
-- url     : https://prove2.me/submissions/4a4f47a3-1791-4b8a-85a4-2dda2ea87fb4

import Mathlib

open Filter Topology

theorem gds_taylor_lower {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (fderiv ℝ f)) (C : ℝ)
    (hC : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (ht : 0 ≤ t) :
    f x + t * ‖gradient f x‖ ^ 2 - C * t ^ 2 * ‖gradient f x‖ ^ 2 / 2 ≤
      f (x + t • gradient f x) := by
  set g := gradient f x with hg
  have hgg : fderiv ℝ f x g = ‖g‖ ^ 2 := by
    rw [hg, gradient, ← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq]
  let ψ : ℝ → ℝ := fun s => f (x + s • g) - s * ‖g‖ ^ 2 + C * s ^ 2 * ‖g‖ ^ 2 / 2
  have hder : ∀ s, HasDerivAt ψ
      (fderiv ℝ f (x + s • g) g - ‖g‖ ^ 2 + C * s * ‖g‖ ^ 2) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x + s • g) g s := by
      simpa using ((hasDerivAt_id s).smul_const g).const_add x
    have h2 := (hf (x + s • g)).hasFDerivAt.comp_hasDerivAt s h1
    have h3 := ((hasDerivAt_id s).mul_const (‖g‖ ^ 2))
    have h4 := (((hasDerivAt_pow 2 s).const_mul C).mul_const (‖g‖ ^ 2)).div_const 2
    exact ((h2.sub h3).add h4 : HasDerivAt ψ _ s).congr_deriv (by simp; ring)
  have hmono : MonotoneOn ψ (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ => (hder s).continuousAt.continuousWithinAt)
      (fun s _ => (hder s).hasDerivWithinAt)
    intro s hs
    rw [interior_Ici] at hs
    have hs0 : 0 ≤ s := le_of_lt hs
    have hmvt : ‖fderiv ℝ f (x + s • g) - fderiv ℝ f x‖ ≤ C * ‖(x + s • g) - x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf2 z) (fun z _ => hC z)
        trivial trivial
    have hnorm : ‖(x + s • g) - x‖ = s * ‖g‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0]
    have hop : |(fderiv ℝ f (x + s • g) - fderiv ℝ f x) g| ≤
        ‖fderiv ℝ f (x + s • g) - fderiv ℝ f x‖ * ‖g‖ := by
      rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
    have hsub : (fderiv ℝ f (x + s • g) - fderiv ℝ f x) g =
        fderiv ℝ f (x + s • g) g - ‖g‖ ^ 2 := by
      rw [sub_apply, hgg]
    rw [hsub] at hop
    have := (abs_le.mp hop).1
    have hb : ‖fderiv ℝ f (x + s • g) - fderiv ℝ f x‖ * ‖g‖ ≤ C * (s * ‖g‖) * ‖g‖ := by
      rw [← hnorm]; exact mul_le_mul_of_nonneg_right hmvt (norm_nonneg _)
    nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) (show t ∈ Set.Ici (0:ℝ) from ht) ht
  simp only [ψ, zero_smul, add_zero, zero_mul, sub_zero] at this
  nlinarith

theorem solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Differentiable ℝ f)
    (hf2 : Differentiable ℝ (fderiv ℝ f)) (hbdd : BddAbove (Set.range f)) (C : ℝ)
    (hC : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) :
    (∀ x, ‖gradient f x‖ ^ 2 ≤ 2 * C * ((⨆ z, f z) - f x)) ∧
      ∃ xs : ℕ → EuclideanSpace ℝ (Fin n), Tendsto (fun k => gradient f (xs k)) atTop (𝓝 0) := by
  have hle : ∀ z, f z ≤ ⨆ z, f z := fun z => le_ciSup hbdd z
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ f) 0)) (hC 0)
  have key : ∀ x, ‖gradient f x‖ ^ 2 ≤ 2 * C * ((⨆ z, f z) - f x) := by
    intro x
    set M := ⨆ z, f z
    set a := ‖gradient f x‖ ^ 2 with ha
    have ha0 : 0 ≤ a := by positivity
    have hT : ∀ t, 0 ≤ t → t * a - C * t ^ 2 * a / 2 ≤ M - f x := by
      intro t ht
      have := gds_taylor_lower f hf hf2 C hC x t ht
      have := hle (x + t • gradient f x)
      linarith
    rcases hC0.lt_or_eq with hCp | hCz
    · have := hT (1 / C) (by positivity)
      have e : 1 / C * a - C * (1 / C) ^ 2 * a / 2 = a / (2 * C) := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)] at this
      linarith
    · subst hCz
      have hMf : 0 ≤ M - f x := by linarith [hle x]
      by_contra hcon
      have hapos : 0 < a := by
        rcases ha0.lt_or_eq with h | h
        · exact h
        · exfalso; apply hcon; rw [← h]; simp
      have := hT ((M - f x) / a + 1) (by positivity)
      have e : ((M - f x) / a + 1) * a = (M - f x) + a := by
        field_simp
      nlinarith
  refine ⟨key, ?_⟩
  have hex : ∀ k : ℕ, ∃ z, (⨆ z, f z) - 1 / ((k : ℝ) + 1) < f z := by
    intro k
    have hk : (0:ℝ) < 1 / ((k:ℝ)+1) := by positivity
    exact exists_lt_of_lt_ciSup (by linarith)
  choose xs hxs using hex
  refine ⟨xs, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hsq : Tendsto (fun k => ‖gradient f (xs k)‖ ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ => 2 * C * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * C)
    apply squeeze_zero (fun k => by positivity) _ hlim
    intro k
    have := key (xs k)
    have := hxs k
    nlinarith
  have := hsq.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using this
