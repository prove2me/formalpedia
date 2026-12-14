-- Prove2me | solution 1 for FourierRankQLB.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:43.504586+00:00
-- url     : https://prove2.me/submissions/f10c9c36-b865-482d-a239-60583b276936

import Mathlib
import Definitions.hex_87.hex_eb.Def_FourierRankQLB_approxSuccess

open FourierRankQLB

private lemma shrink_mem_innerParallel {n : ℕ} {K : Set (Ambient n)} (hK : Convex ℝ K)
    {r δ : ℝ} (hr : Metric.closedBall (0 : Ambient n) r ⊆ K)
    (hδ : 0 < δ) (hδr : δ < r) {z : Ambient n} (hz : z ∈ K) :
    (1 - δ / r) • z ∈ innerParallel K δ := by
  have hrpos := hδ.trans hδr
  have ht := div_pos hδ hrpos
  have ht₁ := (div_lt_one hrpos).mpr hδr
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hw
  have hv : (δ / r)⁻¹ • (w - (1 - δ / r) • z) ∈ K := by
    apply hr
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le,
      inv_mul_le_iff₀ ht, div_mul_cancel₀ _ hrpos.ne']
    exact hw
  have hwK := hK hz hv (sub_nonneg.mpr ht₁.le) ht.le (sub_add_cancel _ _)
  rwa [smul_inv_smul₀ ht.ne', add_comm, sub_add_cancel] at hwK

theorem solution {n : ℕ} {K : Set (Ambient n)} (hKc : IsCompact K) (hKconv : Convex ℝ K)
    {r R δ : ℝ} (hr : Metric.closedBall (0 : Ambient n) r ⊆ K)
    (hR : K ⊆ Metric.closedBall (0 : Ambient n) R) (hδ : 0 < δ) (hδr : δ < r)
    {c y : Ambient n} (hc : ‖c‖ = 1) (hy : y ∈ approxSuccess K c δ) :
    (∃ x ∈ K, ‖x - y‖ ≤ δ ∧ supportFn K c - δ * (R / r + 2) ≤ inner ℝ c x) ∧
      supportFn K c - δ * (R / r + 2) ≤ inner ℝ c y ∧
      inner ℝ c y ≤ supportFn K c + δ := by
  obtain ⟨hdist, hopt⟩ := hy
  have hne : K.Nonempty := ⟨0, hr (Metric.mem_closedBall_self (hδ.trans hδr).le)⟩
  have hproj (v : Ambient n) : inner ℝ c v ≤ ‖v‖ := by
    simpa only [hc, one_mul] using real_inner_le_norm c v
  have hbound {z : Ambient n} (hz : z ∈ K) : inner ℝ c z ≤ R := by
    have hzR := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzR
    exact (hproj z).trans hzR
  have hsupport {S : Set (Ambient n)} (hS : S ⊆ K) {z : Ambient n} (hz : z ∈ S) :
      inner ℝ c z ≤ supportFn S c := by
    unfold supportFn
    refine le_csSup ?_ ⟨z, hz, rfl⟩
    refine ⟨R, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hbound (hS hv)
  have hsub : innerParallel K δ ⊆ K := fun _ hz => hz (Metric.mem_closedBall_self hδ.le)
  -- Each feasible objective value loses at most δ R / r under contraction.
  have hsup : supportFn K c ≤ inner ℝ c y + δ + δ * (R / r) := by
    unfold supportFn
    apply csSup_le (hne.image _)
    rintro _ ⟨z, hz, rfl⟩
    have hshrink := hsupport hsub (shrink_mem_innerParallel hKconv hr hδ hδr hz)
    rw [real_inner_smul_right] at hshrink
    have hloss := mul_le_mul_of_nonneg_left (hbound hz) (div_pos hδ (hδ.trans hδr)).le
    rw [show δ / r * R = δ * (R / r) by ring] at hloss
    linarith only [hshrink, hopt, hloss]
  obtain ⟨x, hx, hxy⟩ := hKc.exists_infDist_eq_dist hne y
  rw [hxy, dist_eq_norm] at hdist
  have hdiff := (hproj (y - x)).trans hdist
  rw [inner_sub_right] at hdiff
  refine ⟨⟨x, hx, by rwa [norm_sub_rev], ?_⟩, ?_, ?_⟩
  · linarith only [hsup, hdiff]
  · linarith only [hsup, hδ]
  · linarith only [hdiff, hsupport (Set.Subset.refl K) hx]
