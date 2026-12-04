-- Prove2me | solution 1 for RSBDDHardness.PolyGap.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:09:57.671336+00:00
-- url     : https://prove2.me/submissions/cffa3bbf-b583-484c-b7cc-9a746e2c7ae9

import Mathlib
import Definitions.hex_37.hex_40.Def_RSBDDHardness_PolyGap_Algebra
open scoped BigOperators
open Classical Polynomial

namespace RSBDDHardness.PolyGap.Lemma61Aux

/-- If `φ((w + c v)^n z) = 0` for every scalar `c` and `n < |F|`, the `X^1` coefficient vanishes. -/
theorem step {F A : Type*} [Field F] [Fintype F] [CommRing A] [Algebra F A]
    (φ : A →ₗ[F] F) (n : ℕ) (hn : n < Fintype.card F) (w v z : A)
    (h : ∀ c : F, φ ((w + c • v) ^ n * z) = 0) :
    (n : F) * φ (w ^ (n - 1) * v * z) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  set Q : F[X] := ∑ m ∈ Finset.range (n + 1),
    C (φ (v ^ m * w ^ (n - m) * z) * (n.choose m : F)) * X ^ m with hQ
  have hev : ∀ c : F, Q.eval c = φ ((w + c • v) ^ n * z) := by
    intro c
    rw [add_comm w, add_pow, Finset.sum_mul, map_sum, hQ, eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (c • v) ^ m * w ^ (n - m) * (n.choose m : A) * z =
        algebraMap F A (c ^ m * (n.choose m : F)) * (v ^ m * w ^ (n - m) * z) := by
      simp only [Algebra.smul_def, mul_pow, map_mul, map_pow, map_natCast]; ring
    rw [this, ← Algebra.smul_def, map_smul, smul_eq_mul]
    simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
  have hQ0 : Q = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q Finset.univ
      (fun c _ => by rw [hev]; exact h c) ?_
    rw [Finset.card_univ]
    refine lt_of_le_of_lt ?_ hn
    refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  have hc := congrArg (fun p : F[X] => p.coeff 1) hQ0
  simp only [hQ, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_ite_eq (Finset.range (n + 1)) 1, if_pos (Finset.mem_range.2 (by omega))] at hc
  rw [Nat.choose_one_right, pow_one] at hc
  rw [← hc]; ring_nf

end RSBDDHardness.PolyGap.Lemma61Aux

open RSBDDHardness.PolyGap in
theorem solution (q t j : ℕ) (P : Polynomial (ZMod q)) (hq : q.Prime) (ht : 1 ≤ t)
    (hP : P.Monic) (hirr : Irreducible P) (hdeg : P.natDegree = 2 * t + 1)
    (hj : 2 ≤ j) (hjq : j < q) :
    powSpan P (Hsp P t : Set (AdjoinRoot P)) j = ⊤ := by
  have : Fact q.Prime := ⟨hq⟩
  by_contra hne
  obtain ⟨φ, hφ0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have hcard : Fintype.card (ZMod q) = q := ZMod.card q
  have hne0 : ∀ n : ℕ, 0 < n → n < q → (n : ZMod q) ≠ 0 := by
    intro n h0 hn h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd h0 h) (by omega)
  have h0 : ∀ x ∈ Hsp P t, φ (x ^ j) = 0 := fun x hx =>
    hle (Submodule.subset_span ⟨x, hx, rfl⟩)
  have h1 : ∀ w ∈ Hsp P t, ∀ v ∈ Hsp P t, φ (w ^ (j - 1) * v) = 0 := by
    intro w hw v hv
    have := RSBDDHardness.PolyGap.Lemma61Aux.step φ j (by omega) w v 1 (fun c => by
      rw [mul_one]; exact h0 _ (Submodule.add_mem _ hw (Submodule.smul_mem _ c hv)))
    rw [mul_one] at this
    exact (mul_eq_zero.1 this).resolve_left (hne0 j (by omega) hjq)
  have h2 : ∀ u ∈ Hsp P t, ∀ v ∈ Hsp P t, ∀ y ∈ Hsp P t, φ (u ^ (j - 2) * v * y) = 0 := by
    intro u hu v hv y hy
    have := RSBDDHardness.PolyGap.Lemma61Aux.step φ (j - 1) (by omega) u v y (fun c =>
      h1 _ (Submodule.add_mem _ hu (Submodule.smul_mem _ c hv)) y hy)
    rw [show j - 1 - 1 = j - 2 by omega] at this
    exact (mul_eq_zero.1 this).resolve_left (hne0 (j - 1) (by omega) (by omega))
  have hmem : ∀ i, i ≤ t → theta P ^ i ∈ Hsp P t := fun i hi =>
    Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
  have h1m : (1 : AdjoinRoot P) ∈ Hsp P t := by simpa using hmem 0 (by omega)
  have hpow : ∀ m, m ≤ 2 * t → φ (theta P ^ m) = 0 := by
    intro m hm
    by_cases hmt : m ≤ t
    · simpa using h2 1 h1m _ (hmem m hmt) 1 h1m
    · have := h2 1 h1m _ (hmem t le_rfl) _ (hmem (m - t) (by omega))
      rwa [one_pow, one_mul, ← pow_add, show t + (m - t) = m by omega] at this
  apply hφ0
  refine (AdjoinRoot.powerBasis' hP).basis.ext fun i => ?_
  have hi : (i : ℕ) < 2 * t + 1 := by
    have h1 := i.2; have h2 := AdjoinRoot.powerBasis'_dim hP; omega
  rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, LinearMap.zero_apply]
  exact hpow _ (by omega)
