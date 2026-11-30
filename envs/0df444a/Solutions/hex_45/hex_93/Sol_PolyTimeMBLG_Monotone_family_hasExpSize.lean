-- Prove2me | solution 1 for PolyTimeMBLG.Monotone.family_hasExpSize
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:23.124208+00:00
-- url     : https://prove2.me/submissions/598ce4d6-e982-47a2-8f5f-c08d8abe978d

import Mathlib
import Definitions.hex_3d.hex_87.Def_PolyTimeMBLG_Monotone_Generation
import Definitions.hex_e0.hex_59.Def_PolyTimeMBLG_Monotone_MonotoneFamily

namespace PolyTimeMBLG.Monotone.FSAux

open Polynomial

theorem eval_le (p : Polynomial ℝ) (n : ℕ) (hn : 1 ≤ n) :
    p.eval (n : ℝ) ≤ ((∑ i ∈ Finset.range (p.natDegree + 1), ⌈|p.coeff i|⌉₊ : ℕ) : ℝ) *
      (n : ℝ) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ i ≤ (n : ℝ) ^ p.natDegree := pow_le_pow_right₀ h1 hi'
  have hpos : (0 : ℝ) ≤ (n : ℝ) ^ i := by positivity
  calc p.coeff i * (n : ℝ) ^ i ≤ |p.coeff i| * (n : ℝ) ^ i :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hpos
    _ ≤ (⌈|p.coeff i|⌉₊ : ℝ) * (n : ℝ) ^ p.natDegree :=
        mul_le_mul (Nat.le_ceil _) hpow hpos (by positivity)

theorem card_le (p : Polynomial ℝ) (n m : ℕ) (hm : p.eval (n : ℝ) ≤ m) :
    (monotoneFamily p n).ncard ≤ (2 ^ n + 1) ^ m := by
  classical
  let ψ : (Fin m → Option (Fin n → Bool)) → Finset (Fin n → Bool) :=
    fun g => Finset.univ.filter (fun x => ∀ i, ∀ t ∈ g i, ¬ x ≤ t)
  have hsub : monotoneFamily p n ⊆ ↑(Finset.univ.image ψ) := by
    rintro L ⟨f, hf, hcard, rfl⟩
    let T : Finset (Fin n → Bool) := Finset.univ.filter (fun x => IsMaxterm f x)
    have hnum : numMaxterms f = T.card := by
      unfold numMaxterms
      rw [← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [T]
    have hT : (T.card : ℝ) ≤ m := by
      rw [← hnum]; linarith
    have hTm : T.card ≤ m := by exact_mod_cast hT
    let g : Fin m → Option (Fin n → Bool) := fun i =>
      if h : i.val < T.card then some (T.equivFin.symm ⟨i.val, h⟩).1 else none
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨g, Finset.mem_univ _, ?_⟩)
    ext x
    simp only [ψ, language, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hfx
      have hfx' : f x = false := by simpa using hfx
      obtain ⟨t, hxt, ht⟩ :=
        Set.Finite.exists_le_maximal (s := {y | f y = false}) (Set.toFinite _) hfx'
      have htT : t ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
      let i : Fin m := ⟨(T.equivFin ⟨t, htT⟩).val, lt_of_lt_of_le (T.equivFin _).2 hTm⟩
      apply h i t _ hxt
      have hi : (i.val) < T.card := (T.equivFin ⟨t, htT⟩).2
      simp only [g, dif_pos hi, Option.mem_def, Option.some.injEq]
      have : (⟨i.val, hi⟩ : Fin T.card) = T.equivFin ⟨t, htT⟩ := rfl
      rw [this, Equiv.symm_apply_apply]
    · intro h i t ht hxt
      have htT : t ∈ T := by
        simp only [g] at ht
        split_ifs at ht with h'
        · simp only [Option.mem_def, Option.some.injEq] at ht
          rw [← ht]; exact (T.equivFin.symm _).2
        · simp at ht
      have hmax : IsMaxterm f t := (Finset.mem_filter.1 htT).2
      have hle := hf hxt
      have hft : f t = false := hmax.1
      rw [h, hft] at hle
      exact absurd hle (by decide)
  calc (monotoneFamily p n).ncard ≤ (↑(Finset.univ.image ψ) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image ψ).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Fin m → Option (Fin n → Bool))).card := Finset.card_image_le
    _ = (2 ^ n + 1) ^ m := by simp

end PolyTimeMBLG.Monotone.FSAux

open PolyTimeMBLG.Monotone Polynomial in
theorem solution (p : Polynomial ℝ) : HasExpSize (monotoneFamily p) := by
  set K : ℕ := ∑ i ∈ Finset.range (p.natDegree + 1), ⌈|p.coeff i|⌉₊ with hK
  refine ⟨(X + 1) * C K * X ^ p.natDegree, fun n hn => ?_⟩
  have h1 := FSAux.card_le p n (K * n ^ p.natDegree) (by
    have := FSAux.eval_le p n hn
    push_cast
    exact this)
  calc (monotoneFamily p n).ncard ≤ (2 ^ n + 1) ^ (K * n ^ p.natDegree) := h1
    _ ≤ (2 ^ (n + 1)) ^ (K * n ^ p.natDegree) := by
        apply Nat.pow_le_pow_left
        rw [pow_succ]
        have := Nat.one_le_two_pow (n := n)
        omega
    _ = 2 ^ ((X + 1) * C K * X ^ p.natDegree : Polynomial ℕ).eval n := by
        rw [← pow_mul]
        congr 1
        simp only [eval_mul, eval_add, eval_X, eval_one, eval_C, eval_pow]
        ring
