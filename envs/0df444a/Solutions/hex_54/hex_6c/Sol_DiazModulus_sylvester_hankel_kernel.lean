-- Prove2me | solution 1 for DiazModulus.sylvester_hankel_kernel
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-12-09T10:24:34.925077+00:00
-- url     : https://prove2.me/submissions/5cc291d8-f272-49e6-a8d6-218525e84cf9

import Mathlib

open Polynomial

namespace DiazModulus

theorem sylB_mem_of_natDegree_lt {k : Type*} [Field k] {f : k[X]} {n : ℕ}
    (h : f.natDegree < n) : f ∈ degreeLT k n := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)

theorem sylB_natDegree_lt_of_mem {k : Type*} [Field k] {f : k[X]} {n : ℕ}
    (hn : 0 < n) (h : f ∈ degreeLT k n) : f.natDegree < n := by
  rw [mem_degreeLT] at h
  by_cases hf : f = 0
  · simp [hf, hn]
  · exact (natDegree_lt_iff_degree_lt hf).2 h

theorem sylB_ann {k : Type*} [Field k] (ψ : k[X] →ₗ[k] k) (w : k[X]) (L : ℕ)
    (h : ∀ s < L, ψ (w * X ^ s) = 0) : ∀ z ∈ degreeLT k L, ψ (w * z) = 0 := by
  classical
  intro z hz
  rw [degreeLT_eq_span_X_pow] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [mul_smul_comm, map_smul, hx, smul_zero]

end DiazModulus

open DiazModulus in
theorem solution {k : Type*} [Field k] (ψ : k[X] →ₗ[k] k) (m ρ : ℕ)
    (K : Submodule k k[X])
    (hK : ∀ f : k[X], f ∈ K ↔
      f ∈ degreeLT k (m + 1) ∧ ∀ g ∈ degreeLT k (m + 1), ψ (f * g) = 0)
    (hne : K ≠ ⊥) (hρ : ρ + Module.finrank k K = m + 1) :
    ∃ w : k[X], w ≠ 0 ∧ w.natDegree ≤ ρ ∧
      (∀ f : k[X], f ∈ K ↔ ∃ z ∈ degreeLT k (m + 1 - ρ), f = w * z) ∧
      ∀ z ∈ degreeLT k (2 * m + 1 - ρ), ψ (w * z) = 0 := by
  classical
  obtain ⟨w0, hw0K, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hex : ∃ e, ∃ w ∈ K, w ≠ 0 ∧ w.natDegree = e := ⟨_, w0, hw0K, hw0, rfl⟩
  obtain ⟨w, hwK, hw0', hwe⟩ := Nat.find_spec hex
  set e := Nat.find hex with he_def
  have hmin : ∀ r ∈ K, r ≠ 0 → e ≤ r.natDegree := fun r hr hr0 =>
    Nat.find_min' hex ⟨r, hr, hr0, rfl⟩
  have hem : e ≤ m := by
    have := sylB_natDegree_lt_of_mem (by omega) ((hK w).1 hwK).1
    omega
  let P : ℕ → Prop := fun t => ∀ s < m + t, ψ (w * X ^ s) = 0
  have hP1 : P 1 := by
    intro s hs
    exact ((hK w).1 hwK).2 (X ^ s) (sylB_mem_of_natDegree_lt (by simp; omega))
  set t := Nat.findGreatest P (m + 1 - e) with ht_def
  have ht1 : 1 ≤ t := Nat.le_findGreatest (by omega) hP1
  have htle : t ≤ m + 1 - e := Nat.findGreatest_le _
  have hPt : P t := Nat.findGreatest_spec (P := P) (m := 1) (by omega) hP1
  -- (a)
  have ha : ∀ z ∈ degreeLT k t, w * z ∈ K := by
    intro z hz
    have hz' := sylB_natDegree_lt_of_mem (by omega) hz
    rw [hK]
    constructor
    · apply sylB_mem_of_natDegree_lt
      have := natDegree_mul_le (p := w) (q := z)
      omega
    · intro g hg
      have hg' := sylB_natDegree_lt_of_mem (by omega) hg
      rw [mul_assoc]
      apply sylB_ann ψ w (m + t) hPt
      apply sylB_mem_of_natDegree_lt
      have := natDegree_mul_le (p := z) (q := g)
      omega
  -- (b)
  have hb : ∀ f ∈ K, f.natDegree < t + e := by
    intro f hf
    have hfm := sylB_natDegree_lt_of_mem (by omega) ((hK f).1 hf).1
    by_cases htm : t = m + 1 - e
    · omega
    have hnot : ¬ P (t + 1) :=
      Nat.findGreatest_is_greatest (P := P) (n := m + 1 - e) (k := t + 1) (by omega) (by omega)
    have hγ : ψ (w * X ^ (m + t)) ≠ 0 := by
      intro hγ
      apply hnot
      intro s hs
      rcases Nat.lt_or_ge s (m + t) with h | h
      · exact hPt s h
      · have : s = m + t := by omega
        rw [this]; exact hγ
    by_contra hD
    push Not at hD
    set D := f.natDegree with hD_def
    have hf0 : f ≠ 0 := by
      intro h; rw [h] at hD_def; simp at hD_def; omega
    set j := m + t - D with hj
    have hXw : X ^ j * w ∈ degreeLT k (m + 1) := by
      apply sylB_mem_of_natDegree_lt
      have := natDegree_mul_le (p := (X ^ j : k[X])) (q := w)
      simp at this
      omega
    have h0 := ((hK f).1 hf).2 _ hXw
    have hpow : (X : k[X]) ^ (m + t) = X ^ j * X ^ D := by
      rw [← pow_add]; congr 1; omega
    have key : f * (X ^ j * w) =
        w * (X ^ j * f.eraseLead) + C f.leadingCoeff * (w * X ^ (m + t)) := by
      rw [hpow]
      conv_lhs => rw [← eraseLead_add_C_mul_X_pow f]
      ring
    have h1 : ψ (w * (X ^ j * f.eraseLead)) = 0 := by
      apply sylB_ann ψ w (m + t) hPt
      apply sylB_mem_of_natDegree_lt
      have := natDegree_mul_le (p := (X ^ j : k[X])) (q := f.eraseLead)
      simp at this
      rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero f with h | h
      · omega
      · rw [h]; simp; omega
    rw [key, map_add, h1, zero_add, C_mul', map_smul, smul_eq_mul] at h0
    rcases mul_eq_zero.1 h0 with h | h
    · exact hf0 (leadingCoeff_eq_zero.1 h)
    · exact hγ h
  -- (c)
  have hc : ∀ f ∈ K, ∃ z ∈ degreeLT k t, f = w * z := by
    intro f hf
    have hfd := hb f hf
    have hdm := EuclideanDomain.div_add_mod f w
    have hr := degree_mod_lt f hw0'
    have hrd : (f % w).natDegree ≤ e := by
      rw [← hwe]; exact natDegree_le_natDegree hr.le
    have hq : f / w ∈ degreeLT k t := by
      apply sylB_mem_of_natDegree_lt
      by_cases hq0 : f / w = 0
      · rw [hq0]; simp; omega
      have h1 := natDegree_mul hw0' hq0
      have h2 : w * (f / w) = f - f % w := eq_sub_of_add_eq hdm
      have h3 := natDegree_sub_le f (f % w)
      rw [← h2, h1, hwe] at h3
      omega
    refine ⟨f / w, hq, ?_⟩
    have hrK : f % w ∈ K := by
      have : f % w = f - w * (f / w) := eq_sub_of_add_eq' hdm
      rw [this]; exact K.sub_mem hf (ha _ hq)
    by_cases hr0 : f % w = 0
    · rw [hr0, add_zero] at hdm; exact hdm.symm
    · exfalso
      have := hmin _ hrK hr0
      have := natDegree_lt_natDegree hr0 hr
      omega
  -- dimension
  have hKeq : K = Submodule.map (LinearMap.mulLeft k w) (degreeLT k t) := by
    ext f
    simp only [Submodule.mem_map, LinearMap.mulLeft_apply]
    constructor
    · intro hf
      obtain ⟨z, hz, rfl⟩ := hc f hf
      exact ⟨z, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ha z hz
  have hfin : Module.finrank k K = t := by
    rw [hKeq, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective
      (LinearMap.mulLeft k w) (mul_right_injective₀ hw0') (degreeLT k t)),
      (degreeLTEquiv k t).finrank_eq, Module.finrank_fin_fun]
  have hρt : ρ = m + 1 - t := by omega
  refine ⟨w, hw0', ?_, ?_, ?_⟩
  · omega
  · intro f
    rw [show m + 1 - ρ = t by omega]
    constructor
    · exact hc f
    · rintro ⟨z, hz, rfl⟩; exact ha z hz
  · rw [show 2 * m + 1 - ρ = m + t by omega]
    exact sylB_ann ψ w (m + t) hPt
