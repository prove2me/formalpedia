-- Prove2me | solution 1 for LL_Lemma3MV617Split.mv_Itilde_eval
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:13:38.398246+00:00
-- url     : https://prove2.me/submissions/dd61b856-1a38-43d4-94c4-8cef4d143a3c

import Mathlib
import Definitions.hex_78.hex_59.Def_LL_Lemma3MV617Split_eC
import Definitions.hex_8e.hex_3a.Def_LL_Lemma3MV617Split_Itilde
import Definitions.hex_5d.hex_67.Def_LL_Lemma3MV617Split_Ttilde

open Real Finset Filter

namespace Sol_LL_Lemma3MV617Split

open LL_Lemma3MV617Split

lemma eC_add' (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma continuous_eC_mul (k : ℝ) : Continuous (fun η : ℝ => eC (η * k)) := by
  unfold eC; fun_prop

lemma integral_eC_int (k : ℤ) :
    (∫ η in (0:ℝ)..1, eC (η * k)) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
    have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (2 * (π:ℂ) * Complex.I * k) ≠ 0 := by
      simp [hpi, Complex.I_ne_zero, hk']
    have h : (fun η : ℝ => eC (η * k)) =
        fun η : ℝ => Complex.exp ((2 * π * Complex.I * k) * η) := by
      funext η; unfold eC; congr 1; push_cast; ring
    rw [h, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * k * ((1:ℝ):ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; congr 1; push_cast; ring
    rw [h1]; simp

theorem mv_Itilde_eval : ∀ β P X : ℝ, 0 ≤ P → ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X →
    (∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * m))) = ((Itilde β P m : ℝ) : ℂ) := by
  intro β P X hP m hm hmX
  set S := Ioc ⌊P⌋₊ ⌊X⌋₊ with hS
  set c : ℕ → ℂ := fun n => (((n : ℝ) ^ (β - 1) : ℝ) : ℂ) with hc
  have hexp : ∀ η : ℝ, Ttilde β P X η ^ 2 * eC (-(η * m)) =
      ∑ a ∈ S, ∑ b ∈ S, c a * c b * eC (η * (((a:ℤ) + b - m : ℤ) : ℝ)) := by
    intro η
    unfold Ttilde
    rw [neg_sq, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [show η * (((a:ℤ) + b - m : ℤ) : ℝ) = η * a + η * b + (-(η * m)) by push_cast; ring]
    rw [eC_add', eC_add']; simp only [hc]; ring
  simp_rw [hexp]
  have hint : ∀ a b : ℕ, (∫ η in (0:ℝ)..1, c a * c b * eC (η * (((a:ℤ) + b - m : ℤ) : ℝ))) =
      if ((a:ℤ) + b - m) = 0 then c a * c b else 0 := by
    intro a b
    rw [intervalIntegral.integral_const_mul, integral_eC_int]
    split_ifs <;> simp
  have hcont : ∀ a b : ℕ, Continuous
      (fun η : ℝ => c a * c b * eC (η * (((a:ℤ) + b - m : ℤ) : ℝ))) :=
    fun a b => by unfold eC; fun_prop
  have hcont2 : ∀ a : ℕ, Continuous
      (fun η : ℝ => ∑ b ∈ S, c a * c b * eC (η * (((a:ℤ) + b - m : ℤ) : ℝ))) :=
    fun a => continuous_finsetSum _ (fun b _ => hcont a b)
  rw [intervalIntegral.integral_finsetSum (fun a _ => (hcont2 a).intervalIntegrable 0 1)]
  rw [Finset.sum_congr rfl (fun a _ =>
    intervalIntegral.integral_finsetSum (fun b _ => (hcont a b).intervalIntegrable 0 1))]
  simp_rw [hint]
  -- now a combinatorial identity
  rw [← Finset.sum_product' (f := fun (a b : ℕ) => if (a:ℤ) + b - m = 0 then c a * c b else 0)]
  rw [← Finset.sum_filter]
  unfold Itilde
  push_cast
  have hPfl : ∀ n : ℕ, ⌊P⌋₊ < n ↔ P < (n:ℝ) := fun n => Nat.floor_lt hP
  refine Finset.sum_nbij' (fun p => (p.1 : ℤ)) (fun k => (k.toNat, (m - k).toNat)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product, hS, Finset.mem_Ioc, Finset.coe_filter,
      Set.mem_setOf_eq, Finset.mem_Ioo] at hab ⊢
    obtain ⟨⟨⟨ha1, ha2⟩, hb1, hb2⟩, hsum⟩ := hab
    have ha := (hPfl a).1 ha1
    have hb := (hPfl b).1 hb1
    have hmr : (m:ℝ) = a + b := by
      have : (m:ℤ) = a + b := by omega
      exact_mod_cast this
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have : (0:ℝ) < a := lt_of_le_of_lt hP ha
      exact_mod_cast this
    · have : (0:ℝ) < b := lt_of_le_of_lt hP hb
      have : (b:ℤ) > 0 := by exact_mod_cast this
      omega
    · push_cast; exact ha
    · push_cast; linarith
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_product, hS, Finset.mem_Ioc, Finset.coe_filter,
      Set.mem_setOf_eq, Finset.mem_Ioo] at hk ⊢
    obtain ⟨⟨hk0, hkm⟩, hPk, hkmP⟩ := hk
    have e1 : ((k.toNat : ℕ) : ℝ) = (k:ℝ) := by
      have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0.le
      exact_mod_cast this
    have e2 : (((m - k).toNat : ℕ) : ℝ) = (m:ℝ) - k := by
      have : (((m - k).toNat : ℕ) : ℤ) = m - k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hkm' : (k:ℝ) < m := by exact_mod_cast hkm
    have hk0' : (0:ℝ) < k := by exact_mod_cast hk0
    refine ⟨⟨⟨(hPfl _).2 (by rw [e1]; exact hPk), Nat.le_floor (by rw [e1]; linarith)⟩,
      (hPfl _).2 (by rw [e2]; linarith), Nat.le_floor (by rw [e2]; linarith)⟩, ?_⟩
    omega
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq] at hab
    obtain ⟨_, hsum⟩ := hab
    simp only [Int.toNat_natCast, Prod.mk.injEq, true_and]
    have : m - (a:ℤ) = b := by omega
    rw [this, Int.toNat_natCast]
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hk
    exact Int.toNat_of_nonneg hk.1.1.le
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.coe_filter, Set.mem_setOf_eq] at hab
    obtain ⟨_, hsum⟩ := hab
    have hmr : (m:ℝ) - a = b := by
      have : (m:ℤ) - a = b := by omega
      exact_mod_cast this
    simp only [hc, Int.cast_natCast, hmr]
    rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    push_cast; ring

end Sol_LL_Lemma3MV617Split

open LL_Lemma3MV617Split in
theorem solution : ∀ β P X : ℝ, 0 ≤ P → ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X →
    (∫ η in (0 : ℝ)..1, Ttilde β P X η ^ 2 * eC (-(η * m))) = ((Itilde β P m : ℝ) : ℂ) := Sol_LL_Lemma3MV617Split.mv_Itilde_eval
