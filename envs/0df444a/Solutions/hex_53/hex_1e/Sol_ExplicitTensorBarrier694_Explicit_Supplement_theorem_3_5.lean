-- Prove2me | solution 1 for ExplicitTensorBarrier694.Explicit.Supplement.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:05:45.283801+00:00
-- url     : https://prove2.me/submissions/f1aaff3e-9042-4790-bca1-7e7e125dc7f0

import Mathlib
import Definitions.hex_3c.hex_53.Def_ExplicitTensorBarrier694_Explicit_Construction
import Theorems.hex_12.hex_ef.Thm_ExplicitTensorBarrier694_Explicit_lemma_2_4
import Theorems.hex_42.hex_84.Thm_ExplicitTensorBarrier694_Explicit_lemma_3_4
import Theorems.hex_a7.hex_95.Thm_ExplicitTensorBarrier694_Explicit_Found_borderRank_transform_le
import Theorems.hex_8f.hex_4b.Thm_ExplicitTensorBarrier694_Explicit_blockTensor_aConcise

open ExplicitTensorBarrier694.Explicit

namespace T35Aux

/-- The real arithmetic of (3.4)–(3.5). -/
lemma arith (x e m : ℝ) (he : 2 ≤ e) (hex : e ≤ x) (hxe : x < e + 1)
    (hup : m * e ^ 2 ≤ x ^ 4) (hlow : x ^ 4 < (m + 1) * e ^ 2) (hm : 0 ≤ m) :
    3 * x ^ 4 - 11 * x ^ 3 ≤
      3 * m * e ^ 2 - 5 * m * e - 2 * e ^ 3 + 2 * m + e ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hx3 : 0 ≤ x ^ 3 := by positivity
  have he0 : 0 < e := by linarith
  -- x ≤ 3e/2
  have hx32 : x ≤ 3 / 2 * e := by linarith
  -- me² ≤ x⁴ ≤ (3/2) e x³
  have h1 : x ^ 4 ≤ 3 / 2 * e * x ^ 3 := by
    have : x ^ 4 = x * x ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hx32 hx3
  have h2 : 5 * m * e * e ≤ 15 / 2 * x ^ 3 * e := by nlinarith
  have h3 : 5 * m * e ≤ 15 / 2 * x ^ 3 := le_of_mul_le_mul_right h2 he0
  have he3 : e ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ he0.le hex 3
  have he2 : 3 * e ^ 2 ≤ 3 / 2 * e ^ 3 := by nlinarith
  nlinarith

/-- Numeric facts for `e = ⌊n^{1/4}⌋`, `m = ⌊n/e²⌋`. -/
lemma nat_facts (n : ℕ) (hn : 16 ≤ n) :
    2 ≤ fourthRoot n ∧ fourthRoot n ^ 4 ≤ n ∧ n < (fourthRoot n + 1) ^ 4 ∧
      fourthRoot n ^ 2 ≤ n / fourthRoot n ^ 2 := by
  have h4 : (4 : ℕ) ≠ 0 := by norm_num
  have hle : fourthRoot n ^ 4 ≤ n := Nat.pow_nthRoot_le (Or.inl h4)
  have hlt : n < (fourthRoot n + 1) ^ 4 := Nat.lt_pow_nthRoot_add_one h4 n
  have h2 : 2 ≤ fourthRoot n := (Nat.le_nthRoot_iff h4).2 (by norm_num; omega)
  refine ⟨h2, hle, hlt, ?_⟩
  have hpos : 0 < fourthRoot n ^ 2 := by positivity
  rw [Nat.le_div_iff_mul_le hpos]
  calc fourthRoot n ^ 2 * fourthRoot n ^ 2 = fourthRoot n ^ 4 := by ring
    _ ≤ n := hle

/-- The coordinate projection removing zero padding. -/
def proj (N n : ℕ) (h : N ≤ n) : Matrix (Fin N) (Fin n) ℂ :=
  fun i i₀ => if i₀ = Fin.castLE h i then 1 else 0

lemma unpad (n : ℕ) (hn : 16 ≤ n) (h : n / fourthRoot n ^ 2 * fourthRoot n ^ 2 ≤ n) :
    (fun i j k => ∑ i₀, ∑ j₀, ∑ k₀, proj _ n h i i₀ * proj _ n h j j₀ * proj _ n h k k₀ *
        complexify (explicitFamily n) i₀ j₀ k₀ :
      Tensor (n / fourthRoot n ^ 2 * fourthRoot n ^ 2) (n / fourthRoot n ^ 2 * fourthRoot n ^ 2)
        (n / fourthRoot n ^ 2 * fourthRoot n ^ 2)) =
      blockTensor (fourthRoot n) (n / fourthRoot n ^ 2) := by
  funext i j k
  simp only [proj, ite_mul, one_mul, zero_mul]
  simp [complexify, explicitFamily, blockTensor, hn]

lemma exists_submodule (N q : ℕ) (h : q ≤ N) :
    ∃ W : Submodule ℂ (Fin N → ℂ), Module.finrank ℂ W = q := by
  have hv : LinearIndependent ℂ ((Pi.basisFun ℂ (Fin N)) ∘ Fin.castLE h) :=
    (Pi.basisFun ℂ (Fin N)).linearIndependent.comp _ (Fin.castLE_injective h)
  exact ⟨_, (finrank_span_eq_card hv).trans (Fintype.card_fin q)⟩

end T35Aux

theorem solution (n : ℕ) (hn : 16 ≤ n) :
    3 * (n : ℝ) - 11 * (n : ℝ) ^ ((3 : ℝ) / 4) ≤
      (borderRank (complexify (explicitFamily n)) : ℝ) := by
  obtain ⟨he2, hle, hlt, hm⟩ := T35Aux.nat_facts n hn
  set e := fourthRoot n with he_def
  set m := n / e ^ 2 with hm_def
  have hNn : m * e ^ 2 ≤ n := Nat.div_mul_le_self n (e ^ 2)
  have hnlt : n < (m + 1) * e ^ 2 := by
    have := Nat.lt_div_mul_add (a := n) (b := e ^ 2) (by positivity)
    rw [← hm_def] at this; linarith
  -- padding
  have hpad : borderRank (blockTensor e m) ≤ borderRank (complexify (explicitFamily n)) := by
    have h := ExplicitTensorBarrier694.Explicit.Found.borderRank_transform_le
      (complexify (explicitFamily n)) (T35Aux.proj _ n hNn) (T35Aux.proj _ n hNn)
      (T35Aux.proj _ n hNn)
    rw [T35Aux.unpad n hn hNn] at h
    exact h
  -- border substitution
  set q := m * (2 * e - 1) with hq_def
  have hq1 : 1 ≤ q := by
    have : 1 ≤ m := le_trans (by nlinarith) hm
    have : 1 ≤ 2 * e - 1 := by omega
    nlinarith
  have hqN : q ≤ m * e ^ 2 := by
    apply Nat.mul_le_mul_left
    have : 2 * e - 1 ≤ e * e := by
      have : 2 * e ≤ e * e := Nat.mul_le_mul_right e he2
      omega
    nlinarith
  have hsub := lemma_2_4 (blockTensor e m) (blockTensor_aConcise e m he2 hm) q hq1 hqN
  -- the restriction minimum
  have hmin : (2 * (e : ℤ) - 1) * ((m : ℤ) * (e : ℤ) - (m : ℤ) - (e : ℤ) ^ 2) ≤
      (restrictionMinimum (blockTensor e m) q : ℤ) := by
    have hne : {r : ℕ | ∃ W : Submodule ℂ (Fin (m * e ^ 2) → ℂ),
        Module.finrank ℂ W = q ∧ borderRank (restrict (blockTensor e m) W) = r}.Nonempty := by
      obtain ⟨W, hW⟩ := T35Aux.exists_submodule _ _ hqN
      exact ⟨_, W, hW, rfl⟩
    obtain ⟨W, hW, hWr⟩ := Nat.sInf_mem hne
    unfold restrictionMinimum
    rw [← hWr]
    exact lemma_3_4 e m he2 hm W hW
  -- assemble
  have hZ : ((m * e ^ 2 : ℕ) : ℤ) - (q : ℤ) + (2 * (e : ℤ) - 1) *
      ((m : ℤ) * (e : ℤ) - (m : ℤ) - (e : ℤ) ^ 2) ≤ (borderRank (complexify (explicitFamily n)) : ℤ) := by
    have : (borderRank (blockTensor e m) : ℤ) ≤ borderRank (complexify (explicitFamily n)) := by
      exact_mod_cast hpad
    linarith
  have hqZ : (q : ℤ) = (m : ℤ) * (2 * (e : ℤ) - 1) := by
    rw [hq_def]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * e)]; ring
  rw [hqZ] at hZ
  have hR : (m : ℝ) * (e : ℝ) ^ 2 - (m : ℝ) * (2 * (e : ℝ) - 1) + (2 * (e : ℝ) - 1) *
      ((m : ℝ) * (e : ℝ) - (m : ℝ) - (e : ℝ) ^ 2) ≤ (borderRank (complexify (explicitFamily n)) : ℝ) := by
    have := (Int.cast_le (R := ℝ)).2 hZ
    push_cast at this
    linarith
  -- real fourth root
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with hx_def
  have hx0 : 0 ≤ x := Real.rpow_nonneg hn0 _
  have hx4 : x ^ 4 = (n : ℝ) := by
    rw [hx_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hx34 : (n : ℝ) ^ ((3 : ℝ) / 4) = x ^ 3 := by
    rw [hx_def, ← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hex : (e : ℝ) ≤ x := by
    have h1 : ((e : ℝ)) ^ 4 ≤ x ^ 4 := by rw [hx4]; exact_mod_cast hle
    exact le_of_pow_le_pow_left₀ (by norm_num) hx0 h1
  have hxe : x < (e : ℝ) + 1 := by
    have h1 : x ^ 4 < ((e : ℝ) + 1) ^ 4 := by rw [hx4]; exact_mod_cast hlt
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h1
  have hup : (m : ℝ) * (e : ℝ) ^ 2 ≤ x ^ 4 := by rw [hx4]; exact_mod_cast hNn
  have hlow : x ^ 4 < ((m : ℝ) + 1) * (e : ℝ) ^ 2 := by rw [hx4]; exact_mod_cast hnlt
  have ha := T35Aux.arith x e m (by exact_mod_cast he2) hex hxe hup hlow (by positivity)
  rw [hx34, ← hx4]
  nlinarith
