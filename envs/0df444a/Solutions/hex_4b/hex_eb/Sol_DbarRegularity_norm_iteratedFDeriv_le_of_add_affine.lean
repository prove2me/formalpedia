-- Prove2me | solution 1 for DbarRegularity.norm_iteratedFDeriv_le_of_add_affine
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:36:04.367941+00:00
-- url     : https://prove2.me/submissions/1c376b05-d182-4319-8de7-ea301239674a

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations



namespace DbarRegularity

open Metric Set Filter Topology

theorem norm_iteratedFDeriv_le_of_add_affine_aux {E Y G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (S : Set E) (hS : IsOpen S) (n : ℕ) (f : E → G) (hf : ContDiffOn ℝ n f S)
    (ι : Y →L[ℝ] E) (hSι : ∀ x ∈ S, ∀ v : Y, x + ι v ∈ S)
    (haff : ∀ x ∈ S, ∀ v v' : Y, f (x + ι (v + v')) = f (x + ι v) + f (x + ι v') - f x)
    (S₀ : Set E) (hS₀ : S₀ ⊆ S) (δ M : ℝ) (hδ : 0 < δ)
    (hM : ∀ x ∈ S₀, ∀ v : Y, ‖v‖ < δ → ∀ m ≤ n, ‖iteratedFDeriv ℝ m f (x + ι v)‖ ≤ M) :
    ∀ x ∈ S₀, ∀ v : Y, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m f (x + ι v)‖ ≤ (3 * M + 4 * M / δ) * (1 + ‖v‖) := by
  intro x hx v m hm
  have hxS : x ∈ S := hS₀ hx
  have hm' : (m : WithTop ℕ∞) ≤ n := by exact_mod_cast hm
  -- the derivative is affine along `ι`
  have hcd : ∀ w : Y, ContDiffAt ℝ m (fun q => f (q + ι w)) x := by
    intro w
    have h1 : ContDiffAt ℝ n f (x + ι w) := hf.contDiffAt (hS.mem_nhds (hSι x hxS w))
    exact (h1.of_le hm').comp x ((contDiffAt_id).add contDiffAt_const)
  have hadd : ∀ w w' : Y, iteratedFDeriv ℝ m f (x + ι (w + w')) =
      iteratedFDeriv ℝ m f (x + ι w) + iteratedFDeriv ℝ m f (x + ι w') -
        iteratedFDeriv ℝ m f x := by
    intro w w'
    have hev : (fun q => f (q + ι (w + w'))) =ᶠ[𝓝 x]
        ((fun q => f (q + ι w)) + (fun q => f (q + ι w'))) - f := by
      filter_upwards [hS.mem_nhds hxS] with q hq
      show f (q + ι (w + w')) = f (q + ι w) + f (q + ι w') - f q
      exact haff q hq w w'
    have h0 : ContDiffAt ℝ m f x := by simpa using hcd 0
    have := (hev.iteratedFDeriv ℝ m).eq_of_nhds
    have e1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) m (ι (w + w')) x
    have e2 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) m (ι w) x
    have e3 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) m (ι w') x
    have e4 := iteratedFDeriv_sub_apply ((hcd w).add (hcd w')) h0
    have e5 := iteratedFDeriv_add_apply (hcd w) (hcd w')
    calc iteratedFDeriv ℝ m f (x + ι (w + w'))
        = iteratedFDeriv ℝ m (fun q => f (q + ι (w + w'))) x := e1.symm
      _ = iteratedFDeriv ℝ m (((fun q => f (q + ι w)) + fun q => f (q + ι w')) - f) x := this
      _ = _ := by
        rw [show ((fun q => f (q + ι w)) + fun q => f (q + ι w')) =
          fun q => f (q + ι w) + f (q + ι w') from rfl, e4,
          show (fun q => f (q + ι w) + f (q + ι w')) =
            ((fun q => f (q + ι w)) + fun q => f (q + ι w')) from rfl, e5, e2, e3]
  set h : Y → _ := fun w => iteratedFDeriv ℝ m f (x + ι w) - iteratedFDeriv ℝ m f x with hh
  have hadd' : ∀ w w', h (w + w') = h w + h w' := by
    intro w w'
    simp only [hh, hadd w w']
    abel
  have hnat : ∀ N : ℕ, ∀ w, h ((N : ℝ) • w) = (N : ℝ) • h w := by
    intro N w
    induction N with
    | zero => simp [hh]
    | succ N ih =>
      rw [Nat.cast_succ, add_smul, one_smul, hadd', ih, add_smul, one_smul]
  have hD0 : ‖iteratedFDeriv ℝ m f x‖ ≤ M := by simpa using hM x hx 0 (by simpa using hδ) m hm
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hD0
  have hsmall : ∀ w : Y, ‖w‖ < δ → ‖h w‖ ≤ 2 * M := by
    intro w hw
    calc ‖h w‖ ≤ ‖iteratedFDeriv ℝ m f (x + ι w)‖ + ‖iteratedFDeriv ℝ m f x‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hM x hx w hw m hm) hD0
      _ = 2 * M := by ring
  -- scale `v` into the small ball
  set N : ℕ := ⌊2 * ‖v‖ / δ⌋₊ + 1 with hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hNgt : 2 * ‖v‖ / δ < N := by
    rw [hN]; push_cast; exact Nat.lt_floor_add_one _
  have hNle : (N : ℝ) ≤ 2 * ‖v‖ / δ + 1 := by
    rw [hN]; push_cast
    have := Nat.floor_le (show 0 ≤ 2 * ‖v‖ / δ by positivity)
    linarith
  set u : Y := (N : ℝ)⁻¹ • v with hu
  have hvu : v = (N : ℝ) • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
  have hus : ‖u‖ < δ := by
    rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hNpos.le, inv_mul_lt_iff₀ hNpos]
    have h2 : 2 * ‖v‖ < N * δ := by rwa [div_lt_iff₀ hδ] at hNgt
    nlinarith [norm_nonneg v]
  have hhv : ‖h v‖ ≤ (2 * ‖v‖ / δ + 1) * (2 * M) := by
    have : h v = (N : ℝ) • h u := by rw [hvu, hnat]
    rw [this, norm_smul, Real.norm_of_nonneg hNpos.le]
    exact mul_le_mul hNle (hsmall u hus) (norm_nonneg _) (by positivity)
  have hfin : iteratedFDeriv ℝ m f (x + ι v) = iteratedFDeriv ℝ m f x + h v := by
    simp [hh]
  rw [hfin]
  calc ‖iteratedFDeriv ℝ m f x + h v‖ ≤ ‖iteratedFDeriv ℝ m f x‖ + ‖h v‖ := norm_add_le _ _
    _ ≤ M + (2 * ‖v‖ / δ + 1) * (2 * M) := add_le_add hD0 hhv
    _ = 3 * M + 4 * M / δ * ‖v‖ := by ring
    _ ≤ (3 * M + 4 * M / δ) * (1 + ‖v‖) := by
        have : 0 ≤ 4 * M / δ := by positivity
        nlinarith [norm_nonneg v]

end DbarRegularity

open DbarRegularity

open Metric Set

theorem solution {E Y G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (S : Set E) (hS : IsOpen S) (n : ℕ) (f : E → G) (hf : ContDiffOn ℝ n f S)
    (ι : Y →L[ℝ] E) (hSι : ∀ x ∈ S, ∀ v : Y, x + ι v ∈ S)
    (haff : ∀ x ∈ S, ∀ v v' : Y, f (x + ι (v + v')) = f (x + ι v) + f (x + ι v') - f x)
    (S₀ : Set E) (hS₀ : S₀ ⊆ S) (δ M : ℝ) (hδ : 0 < δ)
    (hM : ∀ x ∈ S₀, ∀ v : Y, ‖v‖ < δ → ∀ m ≤ n, ‖iteratedFDeriv ℝ m f (x + ι v)‖ ≤ M) :
    ∀ x ∈ S₀, ∀ v : Y, ∀ m ≤ n,
      ‖iteratedFDeriv ℝ m f (x + ι v)‖ ≤ (3 * M + 4 * M / δ) * (1 + ‖v‖) :=
  norm_iteratedFDeriv_le_of_add_affine_aux S hS n f hf ι hSι haff S₀ hS₀ δ M hδ hM
