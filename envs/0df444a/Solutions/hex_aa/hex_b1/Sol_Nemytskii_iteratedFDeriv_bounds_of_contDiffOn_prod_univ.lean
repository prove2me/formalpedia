-- Prove2me | solution 1 for Nemytskii.iteratedFDeriv_bounds_of_contDiffOn_prod_univ
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-08T17:01:37.486863+00:00
-- url     : https://prove2.me/submissions/e05b373a-3ad2-42c6-8c68-7898b0e92cf4

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib

open Metric Set Filter Topology
open scoped ContDiff

/-!
# D-N child (Nemytskii hypotheses from smoothness on `K ×ˢ univ`)

If `Ψ : P × E → F` is `C^∞` on `K ×ˢ univ` (`K` compact with unique differentiability, `E` proper)
and `p : X → P` is continuous with values in `K`, then the partial maps `a ↦ Ψ (p x, a)` are
`C^∞`, and their derivatives are jointly continuous and bounded on `X × closedBall 0 R`.
-/


namespace Nemytskii

namespace DNnem

universe u

variable {X : Type*} [TopologicalSpace X] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

lemma hasFDerivAt_slice {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : P × E → F} {K : Set P}
    (hΨ : ContDiffOn ℝ ∞ Ψ (K ×ˢ univ)) {z : P} (hz : z ∈ K) (a : E) :
    HasFDerivAt (fun a => Ψ (z, a))
      ((fderivWithin ℝ Ψ (K ×ˢ univ) (z, a)).comp (ContinuousLinearMap.inr ℝ P E)) a := by
  have hd : HasFDerivWithinAt Ψ (fderivWithin ℝ Ψ (K ×ˢ univ) (z, a)) (K ×ˢ univ) (z, a) :=
    ((hΨ.differentiableOn (by simp)) _ ⟨hz, trivial⟩).hasFDerivWithinAt
  have hg : HasFDerivAt (fun a : E => (z, a)) (ContinuousLinearMap.inr ℝ P E) a := by
    have := (hasFDerivAt_const (𝕜 := ℝ) z a).prodMk (hasFDerivAt_id a)
    convert this using 1
    · ext v <;> simp
    · ext v <;> simp
  exact hd.comp_hasFDerivAt (f := fun a : E => (z, a)) a hg
    (Eventually.of_forall fun a' => ⟨hz, trivial⟩)

lemma contDiffOn_deriv {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ψ : P × E → F} {K : Set P}
    (hK : UniqueDiffOn ℝ K) (hΨ : ContDiffOn ℝ ∞ Ψ (K ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q => (fderivWithin ℝ Ψ (K ×ˢ univ) q).comp (ContinuousLinearMap.inr ℝ P E))
      (K ×ˢ univ) :=
  (hΨ.fderivWithin (hK.prod uniqueDiffOn_univ) (by simp)).clm_comp contDiffOn_const

theorem bounds_nat (K : Set P) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (p : X → P) (hp : Continuous p) (hpK : ∀ x, p x ∈ K) : ∀ (k : ℕ) {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Ψ : P × E → F),
    ContDiffOn ℝ ∞ Ψ (K ×ˢ univ) →
    Continuous (fun y : X × E => iteratedFDeriv ℝ k (fun a => Ψ (p y.1, a)) y.2) ∧
      ∀ R : ℝ, ∃ C : ℝ, ∀ x, ∀ a ∈ closedBall (0 : E) R,
        ‖iteratedFDeriv ℝ k (fun a => Ψ (p x, a)) a‖ ≤ C
  | 0, E, F, _, _, _, _, _, Ψ, hΨ => by
      have hc : Continuous (fun y : X × E => Ψ (p y.1, y.2)) :=
        hΨ.continuousOn.comp_continuous ((hp.comp continuous_fst).prodMk continuous_snd)
          fun y => ⟨hpK y.1, trivial⟩
      refine ⟨?_, fun R => ?_⟩
      · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
        exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp hc
      · obtain ⟨C, hC⟩ := (hK.prod (isCompact_closedBall (0 : E) R)).exists_bound_of_continuousOn
          (hΨ.continuousOn.mono (prod_mono subset_rfl (subset_univ _)))
        refine ⟨C, fun x a ha => ?_⟩
        rw [norm_iteratedFDeriv_zero]
        exact hC (p x, a) ⟨hpK x, ha⟩
  | k + 1, E, F, _, _, _, _, _, Ψ, hΨ => by
      set Ψ₁ : P × E → (E →L[ℝ] F) :=
        fun q => (fderivWithin ℝ Ψ (K ×ˢ univ) q).comp (ContinuousLinearMap.inr ℝ P E)
      have ih := bounds_nat K hK hKu p hp hpK k Ψ₁ (contDiffOn_deriv hKu hΨ)
      have heq : ∀ x, (fun y => fderiv ℝ (fun a => Ψ (p x, a)) y) = fun a => Ψ₁ (p x, a) := by
        intro x; funext y; exact (hasFDerivAt_slice hΨ (hpK x) y).fderiv
      have hit : ∀ x a, iteratedFDeriv ℝ (k + 1) (fun a => Ψ (p x, a)) a =
          (continuousMultilinearCurryRightEquiv' ℝ k E F).symm
            (iteratedFDeriv ℝ k (fun a => Ψ₁ (p x, a)) a) := by
        intro x a
        rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, heq x]
      refine ⟨?_, fun R => ?_⟩
      · simp only [hit]
        exact (continuousMultilinearCurryRightEquiv' ℝ k E F).symm.continuous.comp ih.1
      · obtain ⟨C, hC⟩ := ih.2 R
        refine ⟨C, fun x a ha => ?_⟩
        rw [hit, LinearIsometryEquiv.norm_map]
        exact hC x a ha

theorem iteratedFDeriv_bounds_of_contDiffOn_prod_univ_aux {X : Type*} [TopologicalSpace X]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : P × E → F) (K : Set P) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (hΨ : ContDiffOn ℝ ∞ Ψ (K ×ˢ univ)) (p : X → P) (hp : Continuous p) (hpK : ∀ x, p x ∈ K) :
    (∀ x, ContDiff ℝ ∞ ((fun x a => Ψ (p x, a)) x)) ∧
      (∀ k : ℕ, Continuous (fun y : X × E => iteratedFDeriv ℝ k ((fun x a => Ψ (p x, a)) y.1) y.2)) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ x, ∀ a ∈ closedBall (0 : E) R,
        ‖iteratedFDeriv ℝ k ((fun x a => Ψ (p x, a)) x) a‖ ≤ C := by
  refine ⟨fun x => ?_, fun k => (bounds_nat K hK hKu p hp hpK k Ψ hΨ).1,
    fun k => (bounds_nat K hK hKu p hp hpK k Ψ hΨ).2⟩
  have : ContDiffOn ℝ ∞ (fun a : E => Ψ (p x, a)) univ :=
    hΨ.comp (contDiffOn_const.prodMk contDiffOn_id) fun a _ => ⟨hpK x, trivial⟩
  exact contDiffOn_univ.1 this

end DNnem

end Nemytskii

open Nemytskii


section SolU

universe u

theorem solution {X : Type*} [TopologicalSpace X]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Ψ : P × E → F) (K : Set P) (hK : IsCompact K) (hKu : UniqueDiffOn ℝ K)
    (hΨ : ContDiffOn ℝ ∞ Ψ (K ×ˢ univ)) (p : X → P) (hp : Continuous p) (hpK : ∀ x, p x ∈ K) :
    (∀ x, ContDiff ℝ ∞ ((fun x a => Ψ (p x, a)) x)) ∧
      (∀ k : ℕ, Continuous (fun y : X × E => iteratedFDeriv ℝ k ((fun x a => Ψ (p x, a)) y.1) y.2)) ∧
      ∀ (k : ℕ) (R : ℝ), ∃ C : ℝ, ∀ x, ∀ a ∈ closedBall (0 : E) R,
        ‖iteratedFDeriv ℝ k ((fun x a => Ψ (p x, a)) x) a‖ ≤ C :=
  Nemytskii.DNnem.iteratedFDeriv_bounds_of_contDiffOn_prod_univ_aux Ψ K hK hKu hΨ p hp hpK

end SolU
