-- Prove2me | solution 1 for StochasticProg.PartitionJensen.exists_supporting_hyperplane
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:19:33.533779+00:00
-- url     : https://prove2.me/submissions/cf819aa1-3925-443a-9e07-be553b6ccfae

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

namespace StochasticProg.PartitionJensen

/-- **Supporting hyperplane of a finite convex function on `ℝ^N`** (the object used in the hint
of §8.2 Exercise 2).
Birge & Louveaux, Introduction to Stochastic Programming, 2nd ed., Springer 2011, Chapter 8,
§8.2, Exercise 2, printed p. 352 (PDF p. 371): "Prove Jensen's inequality, E(g(ξ)) ≥ g(E(ξ)),
by taking an expectation of the points on a supporting hyperplane to g(ξ) at g(E(ξ))."

A real-valued function `g` convex on a convex set `C ⊆ ℝ^N` has, at every point `ξ₀` of the
relative interior of `C`, an affine minorant on `C` that touches it at `ξ₀`: there is `a ∈ ℝ^N`
with `g ξ₀ + ⟨a, ξ - ξ₀⟩ ≤ g ξ` for all `ξ ∈ C`. For `C = ℝ^N` (relative interior `ℝ^N`) this
is a supporting hyperplane at every point.

**Formalization Note.** `ℝ^N` is `EuclideanSpace ℝ (Fin N)`; the relative interior is Mathlib's
`intrinsicInterior`. "Convex" is read as real-valued and convex on a convex set `C`, as for
Theorem 1 of §8.2; no continuity or differentiability is assumed. The hint applies the statement
at the mean `E(ξ)`; a non-vertical supporting hyperplane exists at every relative interior point
of `C` (and need not exist on its relative boundary), so `ξ₀` is any such point. -/
theorem _root_.solution {N : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → ℝ) (hg : ConvexOn ℝ C g)
    (ξ₀ : EuclideanSpace ℝ (Fin N)) (hξ₀ : ξ₀ ∈ intrinsicInterior ℝ C) :
    ∃ a : EuclideanSpace ℝ (Fin N), ∀ ξ ∈ C, g ξ₀ + inner ℝ a (ξ - ξ₀) ≤ g ξ  := by
  classical
  obtain ⟨y0, hy0, hy0e⟩ := mem_intrinsicInterior.1 hξ₀
  have ξC : ξ₀ ∈ C := by
    have h : (y0 : EuclideanSpace ℝ (Fin N)) ∈ C := (interior_subset hy0 :)
    rwa [hy0e] at h
  set V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (affineSpan ℝ C).direction with hV
  have inV : ∀ ξ ∈ C, ξ - ξ₀ ∈ V := by
    intro ξ hξ
    rw [hV, ← vsub_eq_sub]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hξ) (subset_affineSpan ℝ C ξC)
  have span : ∀ v : V, ξ₀ + (v : EuclideanSpace ℝ (Fin N)) ∈ affineSpan ℝ C := by
    intro v
    rw [add_comm, ← vadd_eq_add]
    exact AffineSubspace.vadd_mem_of_mem_direction v.2 (subset_affineSpan ℝ C ξC)
  obtain ⟨r, r0, hr⟩ : ∃ r > 0, ∀ v : V, ‖v‖ < r → ξ₀ + (v : EuclideanSpace ℝ (Fin N)) ∈ C := by
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 isOpen_interior y0 hy0
    refine ⟨r, r0, fun v hv => ?_⟩
    have mem : (⟨ξ₀ + (v : EuclideanSpace ℝ (Fin N)), span v⟩ : affineSpan ℝ C) ∈ Metric.ball y0 r := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      show dist (ξ₀ + (v : EuclideanSpace ℝ (Fin N))) (y0 : EuclideanSpace ℝ (Fin N)) < r
      rw [hy0e, dist_eq_norm, add_sub_cancel_left]
      exact hv
    have := interior_subset (hr mem)
    exact this
  set U : Set V := Metric.ball (0:V) r with hU
  set h : V → ℝ := fun v => g (ξ₀ + (v : EuclideanSpace ℝ (Fin N))) with hh
  have hconv : ConvexOn ℝ U h := by
    refine ⟨convex_ball _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have mx : ξ₀ + (x : EuclideanSpace ℝ (Fin N)) ∈ C := hr x (by simpa [hU] using hx)
    have my : ξ₀ + (y : EuclideanSpace ℝ (Fin N)) ∈ C := hr y (by simpa [hU] using hy)
    have := hg.2 mx my ha hb hab
    have e : a • (ξ₀ + (x : EuclideanSpace ℝ (Fin N))) + b • (ξ₀ + (y : EuclideanSpace ℝ (Fin N)))
        = ξ₀ + ((a • x + b • y : V) : EuclideanSpace ℝ (Fin N)) := by
      rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, smul_add, smul_add, add_add_add_comm,
        ← add_smul, hab, one_smul]
    rw [e] at this
    exact this
  have hcont : ContinuousOn h U := hconv.continuousOn Metric.isOpen_ball
  set A : Set (V × ℝ) := {q | q.1 ∈ U ∧ h q.1 < q.2} with hA
  have Ac : Convex ℝ A := hconv.convex_strict_epigraph
  have Ao : IsOpen A := by
    have cont1 : ContinuousOn (fun q : V × ℝ => q.2 - h q.1) (U ×ˢ Set.univ) :=
      continuousOn_snd.sub (hcont.comp continuousOn_fst (fun q hq => hq.1))
    have o := cont1.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) (isOpen_Ioi (a := (0:ℝ)))
    have e : A = (U ×ˢ Set.univ) ∩ (fun q : V × ℝ => q.2 - h q.1) ⁻¹' Set.Ioi 0 := by
      ext q
      simp only [hA, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage,
        Set.mem_Ioi, sub_pos]
    rw [e]; exact o
  have U0 : (0:V) ∈ U := Metric.mem_ball_self r0
  have h00 : h 0 = g ξ₀ := by simp [hh]
  have notin : ((0:V), h 0) ∉ A := fun ha => lt_irrefl _ ha.2
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point Ac Ao notin
  set c : ℝ := φ ((0:V), (1:ℝ)) with hc
  set ψ : V →L[ℝ] ℝ := φ.comp (ContinuousLinearMap.inl ℝ V ℝ) with hψ
  have rep : ∀ (v : V) (t : ℝ), φ (v, t) = ψ v + t * c := by
    intro v t
    have e : ((v, t) : V × ℝ) = (v, 0) + t • ((0:V), (1:ℝ)) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [e, map_add, map_smul, smul_eq_mul]
    rfl
  have cneg : c < 0 := by
    have mem : ((0:V), h 0 + 1) ∈ A := ⟨U0, by show h 0 < h 0 + 1; linarith⟩
    have := hφ _ mem
    rw [rep, rep] at this
    linarith
  have near : ∀ v ∈ U, ψ v + h v * c ≤ h 0 * c := by
    intro v hv
    by_contra hcon
    have hcon' : h 0 * c < ψ v + h v * c := not_le.1 hcon
    set e : ℝ := (ψ v + h v * c - h 0 * c) / (2 * (-c)) with he
    have e0 : 0 < e := div_pos (by linarith) (by linarith)
    have mem : (v, h v + e) ∈ A := ⟨hv, by show h v < h v + e; linarith⟩
    have h1 := hφ _ mem
    rw [rep, rep, map_zero, zero_add] at h1
    have h2 : e * (2 * (-c)) = ψ v + h v * c - h 0 * c := by
      rw [he, div_mul_cancel₀]
      exact mul_ne_zero two_ne_zero (neg_ne_zero.2 cneg.ne)
    nlinarith
  set L : V →L[ℝ] ℝ := (1 / (-c)) • ψ with hL
  have sub : ∀ v ∈ U, h 0 + L v ≤ h v := by
    intro v hv
    have h1 := near v hv
    have e : L v = ψ v / (-c) := by
      rw [hL, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    have h2 : ψ v / (-c) ≤ h v - h 0 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < -c)]
      nlinarith
    linarith
  set a : V := (InnerProductSpace.toDual ℝ V).symm L with ha
  have inner_a : ∀ v : V, inner ℝ (a : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin N)) = L v := by
    intro v
    rw [← Submodule.coe_inner, ha, InnerProductSpace.toDual_symm_apply]
  refine ⟨(a : EuclideanSpace ℝ (Fin N)), fun ξ hξ => ?_⟩
  set w : V := ⟨ξ - ξ₀, inV ξ hξ⟩ with hw
  have goal : g ξ₀ + L w ≤ g ξ := by
    set t : ℝ := min 1 (r / (2 * (‖w‖ + 1))) with ht
    have t0 : 0 < t := lt_min one_pos (div_pos r0 (by positivity))
    have t1 : t ≤ 1 := min_le_left _ _
    have small : t • w ∈ U := by
      rw [hU, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg t0.le]
      have h1 : t * ‖w‖ ≤ r / (2 * (‖w‖ + 1)) * ‖w‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      have h2 : r / (2 * (‖w‖ + 1)) * ‖w‖ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have := norm_nonneg w
        nlinarith
      linarith
    have h1 := sub _ small
    rw [map_smul, smul_eq_mul] at h1
    have h2 : h (t • w) ≤ (1 - t) * g ξ₀ + t * g ξ := by
      have := hg.2 ξC hξ (sub_nonneg.2 t1) t0.le (by ring)
      have e : (1 - t) • ξ₀ + t • ξ = ξ₀ + ((t • w : V) : EuclideanSpace ℝ (Fin N)) := by
        rw [Submodule.coe_smul]
        show _ = ξ₀ + t • (ξ - ξ₀)
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [e] at this
      exact this
    rw [h00] at h1
    have : t * L w ≤ t * (g ξ - g ξ₀) := by nlinarith
    have := le_of_mul_le_mul_left this t0
    linarith
  have := inner_a w
  rw [show (w : EuclideanSpace ℝ (Fin N)) = ξ - ξ₀ from rfl] at this
  rw [this]
  exact goal


end StochasticProg.PartitionJensen

