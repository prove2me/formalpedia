-- Prove2me | solution 1 for KempeCloning.ham_cloneState
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T15:54:25.993783+00:00
-- url     : https://prove2.me/submissions/a2dbc7d5-5196-48a9-9b3e-de82fb5efcf9

import Definitions.hex_b3.hex_3c.Def_KempeCloning_ham
import Definitions.hex_2a.hex_53.Def_KempeCloning_cloneState

open KempeCloning

private lemma update_occ_a1 (a b c d e x : ℕ) :
    Function.update (occ a b c d e) Mode.a1 x = occ x b c d e := by
  funext k; cases k <;> rfl

private lemma update_occ_a2 (a b c d e x : ℕ) :
    Function.update (occ a b c d e) Mode.a2 x = occ a x c d e := by
  funext k; cases k <;> rfl

private lemma update_occ_b1 (a b c d e x : ℕ) :
    Function.update (occ a b c d e) Mode.b1 x = occ a b x d e := by
  funext k; cases k <;> rfl

private lemma update_occ_b2 (a b c d e x : ℕ) :
    Function.update (occ a b c d e) Mode.b2 x = occ a b c x e := by
  funext k; cases k <;> rfl

private lemma update_occ_c (a b c d e x : ℕ) :
    Function.update (occ a b c d e) Mode.c x = occ a b c d x := by
  funext k; cases k <;> rfl

private lemma ann_single (k : Mode) (n : FockIndex) :
    ann k (Finsupp.single n 1) =
      if n k = 0 then 0
      else ((Real.sqrt (n k : ℝ) : ℝ) : ℂ) • Finsupp.single (Function.update n k (n k - 1)) 1 := by
  simp [ann, Finsupp.linearCombination_single]

private lemma cre_single (k : Mode) (n : FockIndex) :
    cre k (Finsupp.single n 1) =
      ((Real.sqrt ((n k : ℝ) + 1) : ℝ) : ℂ) • Finsupp.single (Function.update n k (n k + 1)) 1 := by
  simp [cre, Finsupp.linearCombination_single]

private noncomputable def hMinus : FockVec →ₗ[ℂ] FockVec :=
  ann Mode.a1 ∘ₗ ann Mode.b2 ∘ₗ cre Mode.c - ann Mode.a2 ∘ₗ ann Mode.b1 ∘ₗ cre Mode.c

private noncomputable def hPlus : FockVec →ₗ[ℂ] FockVec :=
  ann Mode.c ∘ₗ cre Mode.b2 ∘ₗ cre Mode.a1 - ann Mode.c ∘ₗ cre Mode.b1 ∘ₗ cre Mode.a2

private lemma ham_eq_smul_add (γ : ℝ) (ψ : FockVec) :
    ham γ ψ = (γ : ℂ) • (hMinus ψ + hPlus ψ) := by
  simp only [ham, hMinus, hPlus, LinearMap.add_apply, LinearMap.smul_apply, smul_add]

private lemma op_c_b2_a1_zero (a b c d : ℕ) :
    (ann Mode.c ∘ₗ cre Mode.b2 ∘ₗ cre Mode.a1) (Finsupp.single (occ a b c d 0) 1) = 0 := by
  simp only [LinearMap.comp_apply, cre_single, map_smul, ann_single, update_occ_a1, update_occ_b2,
    occ, ↓reduceIte, smul_zero]

private lemma op_c_b1_a2_zero (a b c d : ℕ) :
    (ann Mode.c ∘ₗ cre Mode.b1 ∘ₗ cre Mode.a2) (Finsupp.single (occ a b c d 0) 1) = 0 := by
  simp only [LinearMap.comp_apply, cre_single, map_smul, ann_single, update_occ_a2, update_occ_b1,
    occ, ↓reduceIte, smul_zero]

private lemma op_c_b2_a1_succ (a b c d e : ℕ) :
    (ann Mode.c ∘ₗ cre Mode.b2 ∘ₗ cre Mode.a1) (Finsupp.single (occ a b c d (e + 1)) 1) =
      ((Real.sqrt ((a : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1) * Real.sqrt ((e : ℝ) + 1) : ℝ) : ℂ) •
        Finsupp.single (occ (a + 1) b c (d + 1) e) 1 := by
  simp only [LinearMap.comp_apply, cre_single, map_smul, ann_single, update_occ_a1, update_occ_b2,
    update_occ_c, occ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, smul_smul]
  congr 1
  push_cast
  ring

private lemma op_c_b1_a2_succ (a b c d e : ℕ) :
    (ann Mode.c ∘ₗ cre Mode.b1 ∘ₗ cre Mode.a2) (Finsupp.single (occ a b c d (e + 1)) 1) =
      ((Real.sqrt ((b : ℝ) + 1) * Real.sqrt ((c : ℝ) + 1) * Real.sqrt ((e : ℝ) + 1) : ℝ) : ℂ) •
        Finsupp.single (occ a (b + 1) (c + 1) d e) 1 := by
  simp only [LinearMap.comp_apply, cre_single, map_smul, ann_single, update_occ_a2, update_occ_b1,
    update_occ_c, occ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, smul_smul]
  congr 1
  push_cast
  ring

private lemma op_a1_b2_c_zero (a b c e : ℕ) :
    (ann Mode.a1 ∘ₗ ann Mode.b2 ∘ₗ cre Mode.c) (Finsupp.single (occ a b c 0 e) 1) = 0 := by
  simp only [LinearMap.comp_apply, cre_single, map_smul, ann_single, update_occ_c, occ, ↓reduceIte,
    map_zero, smul_zero]

private lemma op_a2_b1_c_zero (a c d e : ℕ) :
    (ann Mode.a2 ∘ₗ ann Mode.b1 ∘ₗ cre Mode.c) (Finsupp.single (occ a 0 c d e) 1) = 0 := by
  simp only [LinearMap.comp_apply, cre_single, map_smul, ann_single, update_occ_c, occ]
  by_cases hc : c = 0
  · simp [hc]
  · simp only [hc, ↓reduceIte, map_smul, ann_single, update_occ_b1, occ, smul_zero]

private lemma op_a1_b2_c_succ (a b c d e : ℕ) :
    (ann Mode.a1 ∘ₗ ann Mode.b2 ∘ₗ cre Mode.c) (Finsupp.single (occ (a + 1) b c (d + 1) e) 1) =
      ((Real.sqrt ((a : ℝ) + 1) * Real.sqrt ((d : ℝ) + 1) * Real.sqrt ((e : ℝ) + 1) : ℝ) : ℂ) •
        Finsupp.single (occ a b c d (e + 1)) 1 := by
  simp only [LinearMap.comp_apply, cre_single, map_smul, ann_single, update_occ_c, update_occ_b2,
    update_occ_a1, occ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, smul_smul]
  congr 1
  push_cast
  ring

private lemma op_a2_b1_c_succ (a b c d e : ℕ) :
    (ann Mode.a2 ∘ₗ ann Mode.b1 ∘ₗ cre Mode.c) (Finsupp.single (occ a (b + 1) (c + 1) d e) 1) =
      ((Real.sqrt ((b : ℝ) + 1) * Real.sqrt ((c : ℝ) + 1) * Real.sqrt ((e : ℝ) + 1) : ℝ) : ℂ) •
        Finsupp.single (occ a b c d (e + 1)) 1 := by
  simp only [LinearMap.comp_apply, cre_single, map_smul, ann_single, update_occ_c, update_occ_b1,
    update_occ_a2, occ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel, smul_smul]
  congr 1
  push_cast
  ring

private lemma succ_mul_choose (n k : ℕ) :
    (n + 1) * n.choose k = (k + 1) * (n + 1).choose (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
      have h4 : (n + 2).choose (k + 2) = (n + 1).choose (k + 1) + (n + 1).choose (k + 2) :=
        Nat.choose_succ_succ (n + 1) (k + 1)
      calc
        (n + 2) * (n + 1).choose (k + 1)
          = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by rw [h3]; ring
        _ = (n + 1) * n.choose k + (n + 1) * n.choose (k + 1) + (n + 1).choose (k + 1) := by ring
        _ = (k + 1) * (n + 1).choose (k + 1) + (k + 2) * (n + 1).choose (k + 2) +
              (n + 1).choose (k + 1) := by rw [h1, h2]
        _ = (k + 2) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 2)) := by ring
        _ = (k + 2) * (n + 2).choose (k + 2) := by rw [h4]

private lemma choose_step_nat (m k : ℕ) :
    (m + k + 1) * (m + k).choose m = (k + 1) * (m + k + 1).choose m := by
  have h1 : (m + k).choose m = (m + k).choose k := Nat.choose_symm_add (a := m) (b := k)
  have h2 : (m + k + 1).choose m = (m + k + 1).choose (k + 1) := by
    have h := Nat.choose_symm_add (a := m) (b := k + 1)
    simpa [Nat.add_assoc] using h
  rw [h1, h2]
  exact succ_mul_choose (m + k) k

private lemma choose_norm_nat (m l : ℕ) :
    (m + l + 2) * (m + l + 1).choose l = (l + 1) * (m + l + 2).choose (l + 1) :=
  succ_mul_choose (m + l + 1) l

private lemma sqrt_choose_plus (m k : ℕ) :
    Real.sqrt ((m + k).choose m : ℝ) * Real.sqrt ((m + k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) =
      ((k : ℝ) + 1) * Real.sqrt ((m + k + 1).choose m : ℝ) := by
  have hL : 0 ≤ Real.sqrt ((m + k).choose m : ℝ) * Real.sqrt ((m + k : ℝ) + 1) *
      Real.sqrt ((k : ℝ) + 1) := by positivity
  have hR : 0 ≤ ((k : ℝ) + 1) * Real.sqrt ((m + k + 1).choose m : ℝ) := by positivity
  have hsq : (Real.sqrt ((m + k).choose m : ℝ) * Real.sqrt ((m + k : ℝ) + 1) *
      Real.sqrt ((k : ℝ) + 1)) ^ 2 =
      (((k : ℝ) + 1) * Real.sqrt ((m + k + 1).choose m : ℝ)) ^ 2 := by
    have hc : (((m + k + 1 : ℕ) : ℝ) * ((m + k).choose m : ℝ)) =
        (((k + 1 : ℕ) : ℝ) * ((m + k + 1).choose m : ℝ)) := by
      exact_mod_cast choose_step_nat m k
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast at hc
    nlinarith
  exact (sq_eq_sq₀ hL hR).mp hsq

private lemma sqrt_choose_minus (m k : ℕ) :
    Real.sqrt ((m + k + 1).choose m : ℝ) * Real.sqrt ((m + k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) =
      ((m + k : ℝ) + 1) * Real.sqrt ((m + k).choose m : ℝ) := by
  have hL : 0 ≤ Real.sqrt ((m + k + 1).choose m : ℝ) * Real.sqrt ((m + k : ℝ) + 1) *
      Real.sqrt ((k : ℝ) + 1) := by positivity
  have hR : 0 ≤ ((m + k : ℝ) + 1) * Real.sqrt ((m + k).choose m : ℝ) := by positivity
  have hsq : (Real.sqrt ((m + k + 1).choose m : ℝ) * Real.sqrt ((m + k : ℝ) + 1) *
      Real.sqrt ((k : ℝ) + 1)) ^ 2 =
      (((m + k : ℝ) + 1) * Real.sqrt ((m + k).choose m : ℝ)) ^ 2 := by
    have hc : (((m + k + 1 : ℕ) : ℝ) * ((m + k).choose m : ℝ)) =
        (((k + 1 : ℕ) : ℝ) * ((m + k + 1).choose m : ℝ)) := by
      exact_mod_cast choose_step_nat m k
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    push_cast at hc
    nlinarith
  exact (sq_eq_sq₀ hL hR).mp hsq

private noncomputable def unnormState (m N l : ℕ) : FockVec :=
  ∑ i ∈ Finset.range (l + 1),
    (((-1 : ℂ) ^ i) * ((Real.sqrt ((m + l - i).choose m : ℝ) : ℝ) : ℂ)) •
      Finsupp.single (occ (m + l - i) i i (l - i) (N - l)) 1

private lemma cloneState_eq_smul_unnorm (m N l : ℕ) :
    cloneState m N l =
      (((Real.sqrt ((m + l + 1).choose l : ℝ))⁻¹ : ℝ) : ℂ) • unnormState m N l := rfl

private lemma hPlus_unnorm_top (m N : ℕ) : hPlus (unnormState m N N) = 0 := by
  simp only [unnormState, map_sum, map_smul, Nat.sub_self, hPlus, LinearMap.sub_apply]
  apply Finset.sum_eq_zero
  intro i _
  rw [op_c_b2_a1_zero, op_c_b1_a2_zero, sub_self, smul_zero]

private lemma hMinus_unnorm_zero (m N : ℕ) : hMinus (unnormState m N 0) = 0 := by
  simp only [unnormState, Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
    Nat.add_zero, Nat.sub_zero, hMinus, LinearMap.sub_apply, map_smul]
  rw [op_a1_b2_c_zero, op_a2_b1_c_zero, sub_self, smul_zero]

private lemma hPlus_cloneState_top (m N : ℕ) : hPlus (cloneState m N N) = 0 := by
  rw [cloneState_eq_smul_unnorm, map_smul, hPlus_unnorm_top, smul_zero]

private lemma hMinus_cloneState_zero (m N : ℕ) : hMinus (cloneState m N 0) = 0 := by
  rw [cloneState_eq_smul_unnorm, map_smul, hMinus_unnorm_zero, smul_zero]

private lemma hPlus_unnorm (m N l : ℕ) (hl : l < N) :
    hPlus (unnormState m N l) =
      ((((l : ℝ) + 1) * Real.sqrt ((N : ℝ) - l) : ℝ) : ℂ) • unnormState m N (l + 1) := by
  have hNl : N - l = (N - (l + 1)) + 1 := by omega
  have hNl_real : ((N - (l + 1) : ℕ) : ℝ) + 1 = (N : ℝ) - l := by
    have : (N - (l + 1)) + 1 + l = N := by omega
    have hr : ((N - (l + 1) : ℕ) : ℝ) + 1 + (l : ℝ) = (N : ℝ) := by exact_mod_cast this
    linarith
  have hT1 : (ann Mode.c ∘ₗ cre Mode.b2 ∘ₗ cre Mode.a1) (unnormState m N l) =
      ∑ i ∈ Finset.range (l + 2),
        (((-1 : ℂ) ^ i) *
          ((((l + 1 - i : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l) *
            Real.sqrt ((m + (l + 1) - i).choose m : ℝ) : ℝ) : ℂ)) •
          Finsupp.single (occ (m + (l + 1) - i) i i (l + 1 - i) (N - (l + 1))) (1 : ℂ) := by
    rw [unnormState, map_sum]
    conv_rhs => rw [Finset.sum_range_succ]
    have hlast : (((-1 : ℂ) ^ (l + 1)) *
        ((((l + 1 - (l + 1) : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l) *
          Real.sqrt ((m + (l + 1) - (l + 1)).choose m : ℝ) : ℝ) : ℂ)) •
        Finsupp.single (occ (m + (l + 1) - (l + 1)) (l + 1) (l + 1) (l + 1 - (l + 1))
          (N - (l + 1))) (1 : ℂ) = 0 := by simp
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_smul, hNl, op_c_b2_a1_succ, smul_smul]
    have hm1 : m + l - i + 1 = m + (l + 1) - i := by omega
    have hl1 : l - i + 1 = l + 1 - i := by omega
    rw [hm1, hl1]
    congr 1
    have hsqrt := sqrt_choose_plus m (l - i)
    have hmk : m + (l - i) = m + l - i := by omega
    have hmk_r : (m : ℝ) + ((l - i : ℕ) : ℝ) = ((m + l - i : ℕ) : ℝ) := by
      exact_mod_cast hmk
    have hk1_r : ((l - i : ℕ) : ℝ) + 1 = ((l + 1 - i : ℕ) : ℝ) := by exact_mod_cast hl1
    rw [hmk, hm1] at hsqrt
    rw [hNl_real]
    have hcoe : ((Real.sqrt ((m + l - i).choose m : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (((m + l - i : ℕ) : ℝ) + 1) * Real.sqrt (((l - i : ℕ) : ℝ) + 1) *
          Real.sqrt ((N : ℝ) - l) : ℝ) : ℂ) =
        ((((l + 1 - i : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l) *
          Real.sqrt ((m + (l + 1) - i).choose m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← hmk_r, ← hk1_r]
      calc
        Real.sqrt ((m + l - i).choose m : ℝ) *
            (Real.sqrt ((m : ℝ) + ((l - i : ℕ) : ℝ) + 1) *
              Real.sqrt (((l - i : ℕ) : ℝ) + 1) * Real.sqrt ((N : ℝ) - l))
          = (Real.sqrt ((m + l - i).choose m : ℝ) *
              Real.sqrt ((m : ℝ) + ((l - i : ℕ) : ℝ) + 1) *
              Real.sqrt (((l - i : ℕ) : ℝ) + 1)) * Real.sqrt ((N : ℝ) - l) := by ring
        _ = (((l - i : ℕ) : ℝ) + 1) * Real.sqrt ((m + (l + 1) - i).choose m : ℝ) *
              Real.sqrt ((N : ℝ) - l) := by rw [hsqrt]
        _ = (((l - i : ℕ) : ℝ) + 1) * Real.sqrt ((N : ℝ) - l) *
              Real.sqrt ((m + (l + 1) - i).choose m : ℝ) := by ring
    calc
      (-1 : ℂ) ^ i * ((Real.sqrt ((m + l - i).choose m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (((m + l - i : ℕ) : ℝ) + 1) * Real.sqrt (((l - i : ℕ) : ℝ) + 1) *
            Real.sqrt ((N : ℝ) - l) : ℝ) : ℂ)
        = (-1 : ℂ) ^ i * (((Real.sqrt ((m + l - i).choose m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (((m + l - i : ℕ) : ℝ) + 1) * Real.sqrt (((l - i : ℕ) : ℝ) + 1) *
            Real.sqrt ((N : ℝ) - l) : ℝ) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ i *
          ((((l + 1 - i : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l) *
            Real.sqrt ((m + (l + 1) - i).choose m : ℝ) : ℝ) : ℂ) := by rw [hcoe]
  have hT2 : (ann Mode.c ∘ₗ cre Mode.b1 ∘ₗ cre Mode.a2) (unnormState m N l) =
      - ∑ j ∈ Finset.range (l + 2),
        (((-1 : ℂ) ^ j) *
          (((j : ℝ) * Real.sqrt ((N : ℝ) - l) *
            Real.sqrt ((m + (l + 1) - j).choose m : ℝ) : ℝ) : ℂ)) •
          Finsupp.single (occ (m + (l + 1) - j) j j (l + 1 - j) (N - (l + 1))) (1 : ℂ) := by
    rw [unnormState, map_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, zero_smul, add_zero,
      ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_smul, hNl, op_c_b1_a2_succ, smul_smul, ← neg_smul]
    have hm1 : m + (l + 1) - (i + 1) = m + l - i := by omega
    have hl1 : l + 1 - (i + 1) = l - i := by omega
    rw [hm1, hl1]
    congr 1
    rw [hNl_real, pow_succ]
    have hsqi : Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) = (i : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hcoe : ((Real.sqrt ((m + l - i).choose m : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) *
          Real.sqrt ((N : ℝ) - l) : ℝ) : ℂ) =
        (((((i + 1 : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l) *
          Real.sqrt ((m + l - i).choose m : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      push_cast
      calc
        Real.sqrt ((m + l - i).choose m : ℝ) *
            (Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((N : ℝ) - l))
          = Real.sqrt ((m + l - i).choose m : ℝ) * (((i : ℝ) + 1) * Real.sqrt ((N : ℝ) - l)) := by
            rw [hsqi]
        _ = ((i : ℝ) + 1) * Real.sqrt ((N : ℝ) - l) * Real.sqrt ((m + l - i).choose m : ℝ) := by
            ring
    calc
      (-1 : ℂ) ^ i * ((Real.sqrt ((m + l - i).choose m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) *
            Real.sqrt ((N : ℝ) - l) : ℝ) : ℂ)
        = (-1 : ℂ) ^ i * (((Real.sqrt ((m + l - i).choose m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt ((i : ℝ) + 1) * Real.sqrt ((i : ℝ) + 1) *
            Real.sqrt ((N : ℝ) - l) : ℝ) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ i *
          (((((i + 1 : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l) *
            Real.sqrt ((m + l - i).choose m : ℝ)) : ℝ) : ℂ) := by rw [hcoe]
      _ = -((-1 : ℂ) ^ i * (-1) *
          (((((i + 1 : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l) *
            Real.sqrt ((m + l - i).choose m : ℝ)) : ℝ) : ℂ)) := by ring
  rw [hPlus, LinearMap.sub_apply, hT1, hT2, sub_neg_eq_add, ← Finset.sum_add_distrib,
    unnormState, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hil1 : i ≤ l + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← add_smul, smul_smul]
  congr 1
  have hsum : ((l + 1 - i : ℕ) : ℝ) + (i : ℝ) = (l : ℝ) + 1 := by
    have : (l + 1 - i) + i = l + 1 := by omega
    have hr : ((l + 1 - i : ℕ) : ℝ) + (i : ℝ) = ((l + 1 : ℕ) : ℝ) := by exact_mod_cast this
    simpa [Nat.cast_add, Nat.cast_one] using hr
  rw [← mul_add, ← Complex.ofReal_add]
  have hfactor : (((l + 1 - i : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l) *
      Real.sqrt ((m + (l + 1) - i).choose m : ℝ) +
      (i : ℝ) * Real.sqrt ((N : ℝ) - l) * Real.sqrt ((m + (l + 1) - i).choose m : ℝ)) =
      (((l : ℝ) + 1) * Real.sqrt ((N : ℝ) - l)) *
        Real.sqrt ((m + (l + 1) - i).choose m : ℝ) := by
    rw [← hsum]
    ring
  rw [hfactor, Complex.ofReal_mul]
  ring

private lemma hMinus_unnorm (m N l' : ℕ) (hl : l' < N) :
    hMinus (unnormState m N (l' + 1)) =
      ((((m : ℝ) + l' + 2) * Real.sqrt ((N : ℝ) - l') : ℝ) : ℂ) • unnormState m N l' := by
  have hNl : N - (l' + 1) + 1 = N - l' := by omega
  have hNl_real : ((N - (l' + 1) : ℕ) : ℝ) + 1 = (N : ℝ) - l' := by
    have : (N - (l' + 1)) + 1 + l' = N := by omega
    have hr : ((N - (l' + 1) : ℕ) : ℝ) + 1 + (l' : ℝ) = (N : ℝ) := by exact_mod_cast this
    linarith
  have hT1 : (ann Mode.a1 ∘ₗ ann Mode.b2 ∘ₗ cre Mode.c) (unnormState m N (l' + 1)) =
      ∑ i ∈ Finset.range (l' + 1),
        (((-1 : ℂ) ^ i) *
          ((((m + l' + 1 - i : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l') *
            Real.sqrt ((m + l' - i).choose m : ℝ) : ℝ) : ℂ)) •
          Finsupp.single (occ (m + l' - i) i i (l' - i) (N - l')) (1 : ℂ) := by
    rw [unnormState, map_sum, Finset.sum_range_succ]
    have hlast : (ann Mode.a1 ∘ₗ ann Mode.b2 ∘ₗ cre Mode.c)
        ((((-1 : ℂ) ^ (l' + 1)) *
          ((Real.sqrt ((m + (l' + 1) - (l' + 1)).choose m : ℝ) : ℝ) : ℂ)) •
          Finsupp.single (occ (m + (l' + 1) - (l' + 1)) (l' + 1) (l' + 1)
            (l' + 1 - (l' + 1)) (N - (l' + 1))) (1 : ℂ)) = 0 := by
      rw [map_smul, Nat.sub_self, op_a1_b2_c_zero, smul_zero]
    rw [hlast, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i ≤ l' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hm1 : m + (l' + 1) - i = (m + l' - i) + 1 := by omega
    have hl1 : l' + 1 - i = (l' - i) + 1 := by omega
    rw [map_smul, hm1, hl1, op_a1_b2_c_succ, hNl, smul_smul]
    congr 1
    have hsqrt := sqrt_choose_minus m (l' - i)
    have hmk : m + (l' - i) = m + l' - i := by omega
    have hmk_r : (m : ℝ) + ((l' - i : ℕ) : ℝ) = ((m + l' - i : ℕ) : ℝ) := by
      exact_mod_cast hmk
    have hmk1_r : ((m + l' - i : ℕ) : ℝ) + 1 = ((m + l' + 1 - i : ℕ) : ℝ) := by
      have : (m + l' - i) + 1 = m + l' + 1 - i := by omega
      exact_mod_cast this
    rw [hmk] at hsqrt
    rw [hNl_real]
    have hcoe : ((Real.sqrt ((m + l' - i + 1).choose m : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt (((m + l' - i : ℕ) : ℝ) + 1) * Real.sqrt (((l' - i : ℕ) : ℝ) + 1) *
          Real.sqrt ((N : ℝ) - l') : ℝ) : ℂ) =
        ((((m + l' + 1 - i : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l') *
          Real.sqrt ((m + l' - i).choose m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      rw [← hmk1_r, ← hmk_r]
      calc
        Real.sqrt ((m + l' - i + 1).choose m : ℝ) *
            (Real.sqrt ((m : ℝ) + ((l' - i : ℕ) : ℝ) + 1) *
              Real.sqrt (((l' - i : ℕ) : ℝ) + 1) * Real.sqrt ((N : ℝ) - l'))
          = (Real.sqrt ((m + l' - i + 1).choose m : ℝ) *
              Real.sqrt ((m : ℝ) + ((l' - i : ℕ) : ℝ) + 1) *
              Real.sqrt (((l' - i : ℕ) : ℝ) + 1)) * Real.sqrt ((N : ℝ) - l') := by ring
        _ = ((m : ℝ) + ((l' - i : ℕ) : ℝ) + 1) * Real.sqrt ((m + l' - i).choose m : ℝ) *
              Real.sqrt ((N : ℝ) - l') := by rw [hsqrt]
        _ = ((m : ℝ) + ((l' - i : ℕ) : ℝ) + 1) * Real.sqrt ((N : ℝ) - l') *
              Real.sqrt ((m + l' - i).choose m : ℝ) := by ring
    calc
      (-1 : ℂ) ^ i * ((Real.sqrt ((m + l' - i + 1).choose m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (((m + l' - i : ℕ) : ℝ) + 1) * Real.sqrt (((l' - i : ℕ) : ℝ) + 1) *
            Real.sqrt ((N : ℝ) - l') : ℝ) : ℂ)
        = (-1 : ℂ) ^ i * (((Real.sqrt ((m + l' - i + 1).choose m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt (((m + l' - i : ℕ) : ℝ) + 1) * Real.sqrt (((l' - i : ℕ) : ℝ) + 1) *
            Real.sqrt ((N : ℝ) - l') : ℝ) : ℂ)) := by ring
      _ = (-1 : ℂ) ^ i *
          ((((m + l' + 1 - i : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l') *
            Real.sqrt ((m + l' - i).choose m : ℝ) : ℝ) : ℂ) := by rw [hcoe]
  have hT2 : (ann Mode.a2 ∘ₗ ann Mode.b1 ∘ₗ cre Mode.c) (unnormState m N (l' + 1)) =
      - ∑ j ∈ Finset.range (l' + 1),
        (((-1 : ℂ) ^ j) *
          ((((j : ℝ) + 1) * Real.sqrt ((N : ℝ) - l') *
            Real.sqrt ((m + l' - j).choose m : ℝ) : ℝ) : ℂ)) •
          Finsupp.single (occ (m + l' - j) j j (l' - j) (N - l')) (1 : ℂ) := by
    rw [unnormState, map_sum, Finset.sum_range_succ']
    have hfirst : (ann Mode.a2 ∘ₗ ann Mode.b1 ∘ₗ cre Mode.c)
        ((((-1 : ℂ) ^ 0) * ((Real.sqrt ((m + (l' + 1) - 0).choose m : ℝ) : ℝ) : ℂ)) •
          Finsupp.single (occ (m + (l' + 1) - 0) 0 0 (l' + 1 - 0) (N - (l' + 1))) (1 : ℂ)) = 0 := by
      rw [map_smul, op_a2_b1_c_zero, smul_zero]
    rw [hfirst, add_zero, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hjl : j ≤ l' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hm1 : m + (l' + 1) - (j + 1) = m + l' - j := by omega
    have hl1 : l' + 1 - (j + 1) = l' - j := by omega
    rw [map_smul, hm1, hl1, op_a2_b1_c_succ, hNl, smul_smul, ← neg_smul]
    congr 1
    rw [hNl_real, pow_succ]
    have hsqj : Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) = (j : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hcoe : ((Real.sqrt ((m + l' - j).choose m : ℝ) : ℝ) : ℂ) *
        ((Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) *
          Real.sqrt ((N : ℝ) - l') : ℝ) : ℂ) =
        ((((j : ℝ) + 1) * Real.sqrt ((N : ℝ) - l') *
          Real.sqrt ((m + l' - j).choose m : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      calc
        Real.sqrt ((m + l' - j).choose m : ℝ) *
            (Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((N : ℝ) - l'))
          = Real.sqrt ((m + l' - j).choose m : ℝ) * (((j : ℝ) + 1) * Real.sqrt ((N : ℝ) - l')) := by
            rw [hsqj]
        _ = ((j : ℝ) + 1) * Real.sqrt ((N : ℝ) - l') * Real.sqrt ((m + l' - j).choose m : ℝ) := by
            ring
    calc
      (-1 : ℂ) ^ j * (-1) * ((Real.sqrt ((m + l' - j).choose m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) *
            Real.sqrt ((N : ℝ) - l') : ℝ) : ℂ)
        = -((-1 : ℂ) ^ j * (((Real.sqrt ((m + l' - j).choose m : ℝ) : ℝ) : ℂ) *
          ((Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1) *
            Real.sqrt ((N : ℝ) - l') : ℝ) : ℂ))) := by ring
      _ = -((-1 : ℂ) ^ j *
          ((((j : ℝ) + 1) * Real.sqrt ((N : ℝ) - l') *
            Real.sqrt ((m + l' - j).choose m : ℝ) : ℝ) : ℂ)) := by rw [hcoe]
  rw [hMinus, LinearMap.sub_apply, hT1, hT2, sub_neg_eq_add, ← Finset.sum_add_distrib,
    unnormState, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hil : i ≤ l' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [← add_smul, smul_smul]
  congr 1
  have hsum : ((m + l' + 1 - i : ℕ) : ℝ) + ((i : ℝ) + 1) = (m : ℝ) + l' + 2 := by
    have : (m + l' + 1 - i) + i = m + l' + 1 := by omega
    have hr : ((m + l' + 1 - i : ℕ) : ℝ) + (i : ℝ) = ((m + l' + 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at hr
    linarith
  rw [← mul_add, ← Complex.ofReal_add]
  have hfactor : (((m + l' + 1 - i : ℕ) : ℝ) * Real.sqrt ((N : ℝ) - l') *
      Real.sqrt ((m + l' - i).choose m : ℝ) +
      ((i : ℝ) + 1) * Real.sqrt ((N : ℝ) - l') * Real.sqrt ((m + l' - i).choose m : ℝ)) =
      (((m : ℝ) + l' + 2) * Real.sqrt ((N : ℝ) - l')) *
        Real.sqrt ((m + l' - i).choose m : ℝ) := by
    rw [← hsum]
    ring
  rw [hfactor, Complex.ofReal_mul]
  ring

private lemma hPlus_cloneState (m N l : ℕ) (hl : l < N) :
    hPlus (cloneState m N l) =
      ((Real.sqrt (((l : ℝ) + 1) * ((N : ℝ) - l) * ((m : ℝ) + l + 2)) : ℝ) : ℂ) •
        cloneState m N (l + 1) := by
  rw [cloneState_eq_smul_unnorm, map_smul, hPlus_unnorm m N l hl, cloneState_eq_smul_unnorm,
    smul_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpos1 : (0 : ℝ) < Real.sqrt ((m + l + 1).choose l : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))
  have hpos2 : (0 : ℝ) < Real.sqrt ((m + (l + 1) + 1).choose (l + 1) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))
  have hNl : (0 : ℝ) ≤ (N : ℝ) - l := by
    have : (l : ℝ) ≤ N := by exact_mod_cast hl.le
    linarith
  rw [inv_mul_eq_div, ← div_eq_mul_inv, div_eq_div_iff hpos1.ne' hpos2.ne']
  have hL : 0 ≤ ((l : ℝ) + 1) * Real.sqrt ((N : ℝ) - l) *
      Real.sqrt ((m + (l + 1) + 1).choose (l + 1) : ℝ) := by positivity
  have hR : 0 ≤ Real.sqrt (((l : ℝ) + 1) * ((N : ℝ) - l) * ((m : ℝ) + l + 2)) *
      Real.sqrt ((m + l + 1).choose l : ℝ) := by positivity
  apply (sq_eq_sq₀ hL hR).mp
  have hc : (((m + l + 2 : ℕ) : ℝ) * ((m + l + 1).choose l : ℝ)) =
      (((l + 1 : ℕ) : ℝ) * ((m + l + 2).choose (l + 1) : ℝ)) := by
    exact_mod_cast choose_norm_nat m l
  have hidx : m + (l + 1) + 1 = m + l + 2 := by omega
  rw [hidx, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hNl, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast at hc
  calc
    ((l : ℝ) + 1) ^ 2 * ((N : ℝ) - l) * ((m + l + 2).choose (l + 1) : ℝ)
      = ((l : ℝ) + 1) * ((N : ℝ) - l) * (((l : ℝ) + 1) * ((m + l + 2).choose (l + 1) : ℝ)) := by ring
    _ = ((l : ℝ) + 1) * ((N : ℝ) - l) * (((m : ℝ) + l + 2) * ((m + l + 1).choose l : ℝ)) := by rw [← hc]
    _ = ((l : ℝ) + 1) * ((N : ℝ) - l) * ((m : ℝ) + l + 2) * ((m + l + 1).choose l : ℝ) := by ring

private lemma hMinus_cloneState (m N l' : ℕ) (hl : l' < N) :
    hMinus (cloneState m N (l' + 1)) =
      ((Real.sqrt (((l' : ℝ) + 1) * ((N : ℝ) - l') * ((m : ℝ) + l' + 2)) : ℝ) : ℂ) •
        cloneState m N l' := by
  rw [cloneState_eq_smul_unnorm, map_smul, hMinus_unnorm m N l' hl, cloneState_eq_smul_unnorm,
    smul_smul, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpos1 : (0 : ℝ) < Real.sqrt ((m + (l' + 1) + 1).choose (l' + 1) : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))
  have hpos2 : (0 : ℝ) < Real.sqrt ((m + l' + 1).choose l' : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega))
  have hNl : (0 : ℝ) ≤ (N : ℝ) - l' := by
    have : (l' : ℝ) ≤ N := by exact_mod_cast hl.le
    linarith
  rw [inv_mul_eq_div, ← div_eq_mul_inv, div_eq_div_iff hpos1.ne' hpos2.ne']
  have hL : 0 ≤ ((m : ℝ) + l' + 2) * Real.sqrt ((N : ℝ) - l') *
      Real.sqrt ((m + l' + 1).choose l' : ℝ) := by positivity
  have hR : 0 ≤ Real.sqrt (((l' : ℝ) + 1) * ((N : ℝ) - l') * ((m : ℝ) + l' + 2)) *
      Real.sqrt ((m + (l' + 1) + 1).choose (l' + 1) : ℝ) := by positivity
  apply (sq_eq_sq₀ hL hR).mp
  have hc : (((m + l' + 2 : ℕ) : ℝ) * ((m + l' + 1).choose l' : ℝ)) =
      (((l' + 1 : ℕ) : ℝ) * ((m + l' + 2).choose (l' + 1) : ℝ)) := by
    exact_mod_cast choose_norm_nat m l'
  have hidx : m + (l' + 1) + 1 = m + l' + 2 := by omega
  rw [hidx, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hNl, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast at hc
  calc
    ((m : ℝ) + l' + 2) ^ 2 * ((N : ℝ) - l') * ((m + l' + 1).choose l' : ℝ)
      = ((m : ℝ) + l' + 2) * ((N : ℝ) - l') * (((m : ℝ) + l' + 2) * ((m + l' + 1).choose l' : ℝ)) := by ring
    _ = ((m : ℝ) + l' + 2) * ((N : ℝ) - l') * (((l' : ℝ) + 1) * ((m + l' + 2).choose (l' + 1) : ℝ)) := by rw [hc]
    _ = ((l' : ℝ) + 1) * ((N : ℝ) - l') * ((m : ℝ) + l' + 2) * ((m + l' + 2).choose (l' + 1) : ℝ) := by ring

theorem solution (γ : ℝ) (m N : ℕ) :
    (∀ l : ℕ, 1 ≤ l → l < N →
      ham γ (cloneState m N l) =
        (γ : ℂ) •
          ((((Real.sqrt (((l : ℝ) + 1) * ((N : ℝ) - l) * ((m : ℝ) + l + 2)) : ℝ) : ℂ) •
              cloneState m N (l + 1)) +
            (((Real.sqrt ((l : ℝ) * ((N : ℝ) - l + 1) * ((m : ℝ) + l + 1)) : ℝ) : ℂ) •
              cloneState m N (l - 1)))) ∧
    (1 ≤ N →
      ham γ (cloneState m N 0) =
        (γ : ℂ) • (((Real.sqrt ((N : ℝ) * ((m : ℝ) + 2)) : ℝ) : ℂ) • cloneState m N 1)) ∧
    (1 ≤ N →
      ham γ (cloneState m N N) =
        (γ : ℂ) •
          (((Real.sqrt ((N : ℝ) * ((m : ℝ) + N + 1)) : ℝ) : ℂ) • cloneState m N (N - 1))) ∧
    (N = 0 → ham γ (cloneState m N 0) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl1 hlN
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [ham_eq_smul_add, hPlus_cloneState m N (l' + 1) hlN,
      hMinus_cloneState m N l' (by omega), add_comm, Nat.add_sub_cancel]
    congr 2
    push_cast
    ring_nf
  · intro hN
    rw [ham_eq_smul_add, hMinus_cloneState_zero, zero_add, hPlus_cloneState m N 0 (by omega)]
    congr 2
    push_cast
    ring_nf
  · intro hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [ham_eq_smul_add, hPlus_cloneState_top, add_zero,
      hMinus_cloneState m (N' + 1) N' (Nat.lt_succ_self N'), Nat.add_sub_cancel]
    congr 2
    push_cast
    ring_nf
  · rintro rfl
    rw [ham_eq_smul_add, hMinus_cloneState_zero, hPlus_cloneState_top, add_zero, smul_zero]
