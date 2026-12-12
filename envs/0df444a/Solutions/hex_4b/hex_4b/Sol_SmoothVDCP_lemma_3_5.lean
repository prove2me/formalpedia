-- Prove2me | solution 1 for SmoothVDCP.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @agupte
-- created : 2026-12-12T07:14:02.934921+00:00
-- url     : https://prove2.me/submissions/ef3e1332-e787-4b43-91e0-2db1732dfb37

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

open SmoothVDCP

open fwdDiff in
lemma L35_binomCoeff_eq_fwdDiff {p : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g : ZMod p → M) (d : ℕ) : binomCoeff g d = (fwdDiff (1 : ZMod p))^[d] g 0 := by
  rw [fwdDiff_iter_eq_sum_shift, binomCoeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.cast_smul_eq_zsmul (ZMod p)]
  simp

lemma L35_binomCoeff_zero {p : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g : ZMod p → M) : binomCoeff g 0 = g 0 := by
  simp [binomCoeff]

open fwdDiff in
lemma L35_newton {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g : ZMod p → M) (hg : g 0 = 0) (x : ZMod p) :
    g x = ∑ d ∈ Finset.Icc 1 (p - 1), binom x d • binomCoeff g d := by
  have hp := (Fact.out : p.Prime).two_le
  have hx : x.val < p := ZMod.val_lt x
  have h := shift_eq_sum_fwdDiff_iter (1 : ZMod p) g x.val 0
  simp only [nsmul_eq_mul, mul_one, zero_add, ZMod.natCast_zmod_val] at h
  rw [h]
  have e1 : ∑ k ∈ Finset.range (x.val + 1), x.val.choose k • (fwdDiff (1 : ZMod p))^[k] g 0
      = ∑ k ∈ Finset.range p, binom x k • binomCoeff g k := by
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk
      simp [binom, Nat.choose_eq_zero_of_lt (by omega : x.val < k)]
    · intro k _
      rw [← L35_binomCoeff_eq_fwdDiff, ← Nat.cast_smul_eq_nsmul (ZMod p)]
      rfl
  rw [e1]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro k hk
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc] at hk
    have : k = 0 := by omega
    subst this
    simp [L35_binomCoeff_zero, hg]
  · intro k _; rfl

open fwdDiff in
lemma L35_iter_smul_const {M : Type*} [AddCommGroup M] (f : ℕ → ℤ) (v : M) (n : ℕ) :
    (fwdDiff 1)^[n] (fun x : ℕ => f x • v) = fun x => ((fwdDiff 1)^[n] f x) • v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    ext y
    simp [fwdDiff, sub_smul]

open fwdDiff in
lemma L35_unique {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (g : ZMod p → M) (b : ℕ → M)
    (hg : ∀ x : ZMod p, g x = ∑ d ∈ Finset.Icc 1 (p - 1), binom x d • b d)
    (d : ℕ) (hd : d ∈ Finset.Icc 1 (p - 1)) : b d = binomCoeff g d := by
  have hp := (Fact.out : p.Prime).two_le
  simp only [Finset.mem_Icc] at hd
  set G : ℕ → M := fun k => ∑ e ∈ Finset.Icc 1 (p - 1), ((k.choose e : ℤ)) • b e with hG
  have hGg : ∀ k, k < p → g (k : ZMod p) = G k := by
    intro k hk
    rw [hg, hG]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [binom, ZMod.val_natCast_of_lt hk, ← Int.cast_smul_eq_zsmul (ZMod p)]
    simp
  have h1 : binomCoeff g d = (fwdDiff 1)^[d] G 0 := by
    rw [fwdDiff_iter_eq_sum_shift, binomCoeff]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    rw [hGg k (by omega), ← Int.cast_smul_eq_zsmul (ZMod p)]
    simp
  have h2 : G = ∑ e ∈ Finset.Icc 1 (p - 1), fun k : ℕ => ((k.choose e : ℤ)) • b e := by
    ext k; simp [hG, Finset.sum_apply]
  rw [h1, h2, fwdDiff_iter_finsetSum, Finset.sum_apply]
  simp_rw [L35_iter_smul_const, fwdDiff_iter_choose_zero]
  rw [Finset.sum_eq_single d]
  · simp
  · intro e _ he; simp [Ne.symm he]
  · intro h; exact absurd (Finset.mem_Icc.mpr hd) h

lemma L35_map_uniform {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (f : α → β) (hf : Function.Bijective f) :
    PMF.map f (PMF.uniformOfFintype α) = PMF.uniformOfFintype β := by
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply]
  obtain ⟨a, rfl⟩ := hf.2 b
  rw [tsum_eq_single a]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_of_bijective hf]
  · intro a' ha'
    simp [(hf.1.ne ha').symm]

theorem solution (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (∀ g : ZMod p → (Fin n → ZMod p), g 0 = 0 →
        ∀ x : ZMod p, g x = ∑ d ∈ Finset.Icc 1 (p - 1), binom x d • binomCoeff g d) ∧
    (∀ (g : ZMod p → (Fin n → ZMod p)) (b : ℕ → (Fin n → ZMod p)),
        (∀ x : ZMod p, g x = ∑ d ∈ Finset.Icc 1 (p - 1), binom x d • b d) →
        ∀ d ∈ Finset.Icc 1 (p - 1), b d = binomCoeff g d) ∧
    PMF.map (fun g : Vanishing p (Fin n → ZMod p) =>
        fun d : Fin (p - 1) => binomCoeff g.1 (d.val + 1)) (PMF.uniformOfFintype _) =
      PMF.uniformOfFintype (Fin (p - 1) → Fin n → ZMod p) := by
  refine ⟨fun g hg x => L35_newton g hg x, fun g b hg d hd => L35_unique g b hg d hd, ?_⟩
  have hp := (Fact.out : p.Prime).two_le
  apply L35_map_uniform
  constructor
  · intro g g' h
    apply Subtype.ext
    funext x
    rw [L35_newton g.1 g.2 x, L35_newton g'.1 g'.2 x]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_Icc] at hd
    have := congrFun h ⟨d - 1, by omega⟩
    simp only at this
    rw [show d - 1 + 1 = d by omega] at this
    rw [this]
  · intro c
    let b : ℕ → (Fin n → ZMod p) := fun e => if h : e - 1 < p - 1 then c ⟨e - 1, h⟩ else 0
    let g : ZMod p → (Fin n → ZMod p) := fun x => ∑ d ∈ Finset.Icc 1 (p - 1), binom x d • b d
    have hg0 : g 0 = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      simp only [Finset.mem_Icc] at hd
      simp [binom, Nat.choose_eq_zero_of_lt (by omega : 0 < d)]
    refine ⟨⟨g, hg0⟩, ?_⟩
    funext d
    have := L35_unique g b (fun x => rfl) (d.val + 1)
      (by simp only [Finset.mem_Icc]; omega)
    simp only
    rw [← this]
    simp [b, d.isLt]
