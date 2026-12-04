-- Prove2me | solution 2 for Miyadera2026.simple_roots
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-03T14:21:59.060706+00:00
-- url     : https://prove2.me/submissions/41a41723-4f22-4a5d-90ee-9037b03c21dd

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs

namespace Miyadera2026.Lib

open Finset

variable {R : Type*} [CommRing R]

/-- Whether the last two answers of `ε` are equal (the current run has length two). -/
def runTwo {m : ℕ} (ε : Fin (m + 1) → Bool) : Bool :=
  if h : 0 < m then ε ⟨m - 1, by omega⟩ == ε (Fin.last m) else false

theorem snoc_val {m : ℕ} (ε : Fin (m + 1) → Bool) (b : Bool) (k : ℕ) (hk : k < m + 2) :
    (Fin.snoc ε b : Fin (m + 2) → Bool) ⟨k, hk⟩ = if h : k < m + 1 then ε ⟨k, h⟩ else b := by
  simp [Fin.snoc]

theorem adm_snoc {m : ℕ} (ε : Fin (m + 1) → Bool) (b : Bool) :
    IsAdmissible (Fin.snoc ε b : Fin (m + 2) → Bool) ↔
      IsAdmissible ε ∧ ¬ (runTwo ε = true ∧ b = ε (Fin.last m)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj hc
      have := h ⟨j.val, by omega⟩ (by simp; omega)
      simp only [snoc_val] at this
      rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)] at this
      exact this hc
    · rintro ⟨hr, hb⟩
      unfold runTwo at hr
      split_ifs at hr with hm
      · have := h ⟨m - 1, by omega⟩ (by simp; omega)
        simp only [snoc_val] at this
        rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by omega)] at this
        apply this
        have e1 : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          ext; simp; omega
        rw [e1]
        exact ⟨by simpa using hr, hb.symm⟩
  · rintro ⟨h, hr⟩ ⟨j, hjlt⟩ hj hc
    simp only [snoc_val] at hc
    simp only at hj
    by_cases hj2 : j + 2 < m + 1
    · rw [dif_pos (by omega), dif_pos (by omega), dif_pos hj2] at hc
      exact h ⟨j, by omega⟩ hj2 hc
    · rw [dif_pos (by omega), dif_pos (by omega), dif_neg hj2] at hc
      apply hr
      have hm : 0 < m := by omega
      have e1 : (⟨j + 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
        ext; simp; omega
      have e0 : (⟨j, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by
        ext; simp; omega
      rw [e1, e0] at hc
      refine ⟨?_, hc.2.symm⟩
      unfold runTwo
      rw [dif_pos hm]
      simpa using hc.1

theorem runTwo_snoc {m : ℕ} (ε : Fin (m + 1) → Bool) (b : Bool) :
    runTwo (Fin.snoc ε b : Fin (m + 2) → Bool) = (ε (Fin.last m) == b) := by
  unfold runTwo
  rw [dif_pos (by omega)]
  have h1 : (Fin.snoc ε b : Fin (m + 2) → Bool) ⟨m + 1 - 1, by omega⟩ = ε (Fin.last m) := by
    rw [snoc_val, dif_pos (by omega)]; rfl
  rw [h1, Fin.snoc_last]

/-- Weighted state sums: admissible keys of length `m + 1` ending in answer `σ` with run flag `r`,
weighted by `∏ₖ φ k (ε k)`. -/
def S (φ : ℕ → Bool → R) (m : ℕ) (σ r : Bool) : R :=
  ∑ ε ∈ (adm (m + 1)).filter (fun ε => ε (Fin.last m) = σ ∧ runTwo ε = r),
    ∏ k : Fin (m + 1), φ k (ε k)

theorem sum_snoc {m : ℕ} (f : (Fin (m + 2) → Bool) → R) :
    ∑ ε, f ε = ∑ b : Bool, ∑ ε : Fin (m + 1) → Bool, f (Fin.snoc ε b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.snocEquiv fun _ => Bool) _ _ (fun _ => rfl)).symm

theorem S_zero (φ : ℕ → Bool → R) (σ r : Bool) : S φ 0 σ r = if r then 0 else φ 0 σ := by
  unfold S
  have hadm : ∀ ε : Fin 1 → Bool, IsAdmissible ε := fun ε j hj => by omega
  have hrun : ∀ ε : Fin 1 → Bool, runTwo ε = false := fun ε => by simp [runTwo]
  rw [Finset.sum_filter]
  simp only [adm, Finset.filter_true_of_mem (fun ε _ => hadm ε), hrun]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b => if b = σ ∧ false = r then φ 0 b else 0)]
  · cases r <;> cases σ <;> simp
  · intro ε
    simp

theorem S_succ (φ : ℕ → Bool → R) (m : ℕ) (σ : Bool) :
    S φ (m + 1) σ false = φ (m + 1) σ * (S φ m (!σ) false + S φ m (!σ) true) ∧
    S φ (m + 1) σ true = φ (m + 1) σ * S φ m σ false := by
  have key : ∀ r : Bool, S φ (m + 1) σ r = ∑ ε : Fin (m + 1) → Bool,
      if IsAdmissible ε ∧ ¬ (runTwo ε = true ∧ σ = ε (Fin.last m)) ∧ (ε (Fin.last m) == σ) = r
      then (∏ k : Fin (m + 1), φ k (ε k)) * φ (m + 1) σ else 0 := by
    intro r
    unfold S
    rw [Finset.sum_filter, adm, Finset.sum_filter, sum_snoc]
    rw [Fintype.sum_bool]
    have hcond : ∀ (b : Bool) (ε : Fin (m + 1) → Bool),
        (IsAdmissible (Fin.snoc ε b : Fin (m + 2) → Bool) ∧
          ((Fin.snoc ε b : Fin (m + 2) → Bool) (Fin.last (m + 1)) = σ ∧
            runTwo (Fin.snoc ε b : Fin (m + 2) → Bool) = r)) ↔
        (b = σ ∧ (IsAdmissible ε ∧ ¬ (runTwo ε = true ∧ σ = ε (Fin.last m)) ∧
          (ε (Fin.last m) == σ) = r)) := by
      intro b ε
      rw [adm_snoc, Fin.snoc_last, runTwo_snoc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        subst h3
        exact ⟨rfl, h1, h2, h4⟩
      · rintro ⟨rfl, h1, h2, h4⟩
        exact ⟨⟨h1, h2⟩, rfl, h4⟩
    have hprod : ∀ (b : Bool) (ε : Fin (m + 1) → Bool),
        ∏ k : Fin (m + 2), φ k ((Fin.snoc ε b : Fin (m + 2) → Bool) k) =
          (∏ k : Fin (m + 1), φ k (ε k)) * φ (m + 1) b := by
      intro b ε
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [← ite_and]
    simp only [hcond, hprod]
    cases σ <;> simp
  constructor
  · rw [key]
    unfold S
    simp only [Finset.sum_filter, adm]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ε _ => ?_
    by_cases ha : IsAdmissible ε <;> by_cases hl : ε (Fin.last m) = σ <;>
      cases hr : runTwo ε <;> cases σ <;> simp_all [mul_comm]
  · rw [key]
    unfold S
    simp only [Finset.sum_filter, adm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    by_cases ha : IsAdmissible ε <;> by_cases hl : ε (Fin.last m) = σ <;>
      cases hr : runTwo ε <;> cases σ <;> simp_all [mul_comm]

/-- The full weighted sum splits over the four end states. -/
theorem sum_adm_eq_S (φ : ℕ → Bool → R) (m : ℕ) :
    ∑ ε ∈ adm (m + 1), ∏ k : Fin (m + 1), φ k (ε k) =
      S φ m true false + S φ m true true + S φ m false false + S φ m false true := by
  unfold S
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  cases h1 : ε (Fin.last m) <;> cases h2 : runTwo ε <;> simp


/-! ### Pair correlations (Proposition 3.2) -/

open Matrix

/-- Weights for the correlation `εᵢ εₚ`. -/
def phiC (i p : ℕ) (k : ℕ) (b : Bool) : ℤ :=
  (if k = i then sgn b else 1) * (if k = p then sgn b else 1)

/-- Phase coefficient at position `m`. -/
def cC (i p m : ℕ) (σ : Bool) : ℤ := if i ≤ m ∧ m < p then sgn σ else 1

/-- Phase-reduced state vector. -/
def Y (i p m : ℕ) (r : Bool) : ℤ :=
  cC i p m true * S (phiC i p) m true r + cC i p m false * S (phiC i p) m false r

def Yv (i p m : ℕ) : Fin 2 → ℤ := ![Y i p m false, Y i p m true]

theorem Yv_zero (i p : ℕ) (hip : i ≤ p) : Yv i p 0 = 2 • e1 := by
  ext k
  fin_cases k
  · simp [Yv, Y, S_zero, cC, phiC, e1, sgn]
    split_ifs <;> omega
  · simp [Yv, Y, S_zero, cC, phiC, e1, sgn]

theorem Yv_succ (i p m : ℕ) (hip : i ≤ p) :
    Yv i p (m + 1) = (if i ≤ m ∧ m < p then matA else matB) *ᵥ Yv i p m := by
  have hT := (S_succ (phiC i p) m true)
  have hF := (S_succ (phiC i p) m false)
  ext k
  fin_cases k
  · simp only [Yv, Y, hT.1, hF.1, Bool.not_true, Bool.not_false, cC, phiC, matA, matB,
      mulVec, dotProduct, Fin.sum_univ_two]
    split_ifs <;> (try omega) <;> simp [sgn] <;> ring
  · simp only [Yv, Y, hT.2, hF.2, cC, phiC, matA, matB, mulVec, dotProduct, Fin.sum_univ_two]
    split_ifs <;> (try omega) <;> simp [sgn]

theorem Yv_formula (i p : ℕ) (hip : i ≤ p) (m : ℕ) :
    Yv i p m = (matB ^ (m - p) * matA ^ (min m p - min m i) * matB ^ (min m i)) *ᵥ (2 • e1) := by
  induction m with
  | zero => simp [Yv_zero i p hip]
  | succ m ih =>
    rw [Yv_succ i p m hip, ih, mulVec_mulVec]
    congr 1
    by_cases h1 : m < i
    · have e1' : m - p = 0 := by omega
      have e2 : min m p - min m i = 0 := by omega
      have e3 : min m i = m := by omega
      have e4 : m + 1 - p = 0 := by omega
      have e5 : min (m + 1) p - min (m + 1) i = 0 := by omega
      have e6 : min (m + 1) i = m + 1 := by omega
      rw [if_neg (by omega), e1', e2, e3, e4, e5, e6]
      simp [pow_succ']
    · by_cases h2 : m < p
      · have e1' : m - p = 0 := by omega
        have e2 : min m p - min m i = m - i := by omega
        have e3 : min m i = i := by omega
        have e4 : m + 1 - p = 0 := by omega
        have e5 : min (m + 1) p - min (m + 1) i = m - i + 1 := by omega
        have e6 : min (m + 1) i = i := by omega
        rw [if_pos (by omega), e1', e2, e3, e4, e5, e6]
        simp [pow_succ', mul_assoc]
      · have e1' : m + 1 - p = m - p + 1 := by omega
        have e2 : min m p - min m i = p - i := by omega
        have e3 : min m i = i := by omega
        have e5 : min (m + 1) p - min (m + 1) i = p - i := by omega
        have e6 : min (m + 1) i = i := by omega
        rw [if_neg (by omega), e1', e2, e3, e5, e6]
        simp [pow_succ', mul_assoc]

theorem prod_phiC (i p m : ℕ) (hi : i < m + 1) (hp : p < m + 1) (ε : Fin (m + 1) → Bool) :
    ∏ k : Fin (m + 1), phiC i p k (ε k) = sgn (ε ⟨i, hi⟩) * sgn (ε ⟨p, hp⟩) := by
  unfold phiC
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_eq_single ⟨i, hi⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h; exact hb (Fin.ext h)
    · simp
  · rw [Finset.prod_eq_single ⟨p, hp⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h; exact hb (Fin.ext h)
    · simp

theorem pair_corr (n : ℕ) (i p : Fin n) (hip : i ≤ p) :
    ∑ ε ∈ adm n, sgn (ε i) * sgn (ε p) =
      2 * (one2 ⬝ᵥ ((matB ^ (n - 1 - p.val) * matA ^ (p.val - i.val) * matB ^ i.val) *ᵥ e1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  have hip' : i.val ≤ p.val := hip
  have h1 := sum_adm_eq_S (phiC i.val p.val) m
  have h2 : ∀ ε ∈ adm (m + 1), sgn (ε i) * sgn (ε p) = ∏ k : Fin (m + 1), phiC i p k (ε k) := by
    intro ε _
    rw [prod_phiC i p m i.isLt p.isLt]
  rw [Finset.sum_congr rfl h2, h1]
  have hY := Yv_formula i p hip' m
  have hm : min m p = p := by have := p.isLt; omega
  have hm' : min m i = i := by have := i.isLt; omega
  rw [hm, hm'] at hY
  have hYf : Y i p m false + Y i p m true = one2 ⬝ᵥ Yv i p m := by
    simp [Yv, one2, dotProduct, Fin.sum_univ_two]
  have hc : ∀ σ, cC i p m σ = 1 := by
    intro σ; unfold cC; rw [if_neg]; have := p.isLt; omega
  have : S (phiC i p) m true false + S (phiC i p) m true true + S (phiC i p) m false false +
      S (phiC i p) m false true = Y i p m false + Y i p m true := by
    simp only [Y, hc]; ring
  rw [this, hYf, hY]
  simp only [Nat.add_sub_cancel, mulVec_smul, dotProduct_smul]
  rw [two_nsmul, two_mul]

/-! ### The closed formula for `Wᵢ(n)` (Theorem 4.1) -/

/-- Fibonacci numbers as integers. -/
abbrev F (k : ℕ) : ℤ := (Nat.fib k : ℤ)

theorem F_add_two (k : ℕ) : F (k + 2) = F k + F (k + 1) := by
  simp only [F, Nat.fib_add_two]; push_cast; ring

theorem B_pow_e1 (k : ℕ) : matB ^ k *ᵥ e1 = ![F (k + 1), F k] := by
  induction k with
  | zero => ext j; fin_cases j <;> simp [e1, F]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih]
    ext j; fin_cases j <;> simp [matB, mulVec, dotProduct, Fin.sum_univ_two, F_add_two]
    all_goals ring

theorem one2_B_pow (k : ℕ) : one2 ᵥ* matB ^ k = ![F (k + 2), F (k + 1)] := by
  induction k with
  | zero => ext j; fin_cases j <;> simp [one2, F]
  | succ k ih =>
    rw [pow_succ, ← vecMul_vecMul, ih]
    ext j; fin_cases j <;> simp [matB, vecMul, dotProduct, Fin.sum_univ_two, F_add_two]
    all_goals ring

theorem matA_pow_three : matA ^ 3 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [matA, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]

theorem matA_pow_mod (t : ℕ) : matA ^ t = matA ^ (t % 3) := by
  conv_lhs => rw [← Nat.div_add_mod t 3, pow_add, pow_mul, matA_pow_three, one_pow, one_mul]

/-- The three correlation shapes. -/
def cc (r L M : ℕ) : ℤ :=
  if r % 3 = 0 then F (M + 2) * F (L + 1) + F (M + 1) * F L
  else if r % 3 = 1 then -F M * F (L + 1) - F (M + 2) * F L
  else -F (M + 1) * F (L + 1) + F M * F L

theorem corr_cc (a t L : ℕ) :
    one2 ⬝ᵥ ((matB ^ a * matA ^ t * matB ^ L) *ᵥ e1) = cc t L a := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, B_pow_e1, one2_B_pow, matA_pow_mod]
  have h3 : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
  unfold cc
  have ha := F_add_two a
  interval_cases h : t % 3 <;>
    simp [matA, pow_succ, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, ha] <;> ring

theorem cc_symm (r a b : ℕ) : cc r a b = cc r b a := by
  unfold cc
  have ha := F_add_two a
  have hb := F_add_two b
  split_ifs
  · rw [ha, hb]; ring
  · rw [ha, hb]; ring
  · ring

theorem cc_mod (r L M : ℕ) : cc (r % 3) L M = cc r L M := by
  simp [cc]

theorem cc0 (L M : ℕ) : cc 0 L M = F (M + 2) * F (L + 1) + F (M + 1) * F L := by simp [cc]
theorem cc1 (L M : ℕ) : cc 1 L M = -F M * F (L + 1) - F (M + 2) * F L := by simp [cc]
theorem cc2 (L M : ℕ) : cc 2 L M = -F (M + 1) * F (L + 1) + F M * F L := by simp [cc]

/-- `g` with natural-index Fibonacci numbers. -/
def gN (m x : ℕ) : ℤ :=
  if m % 3 = 0 then F x + F (x + 2) else if m % 3 = 1 then F (x + 1) - F x else -F (x + 3)

theorem fibZ_nat (k : ℕ) : fibZ k = F k := by
  simp [fibZ, F]

theorem fibZ_sub_one (x : ℕ) : fibZ ((x : ℤ) - 1) = F (x + 1) - F x := by
  rcases x with _ | x
  · simp [fibZ, F]
  · have : ((x + 1 : ℕ) : ℤ) - 1 = (x : ℕ) := by push_cast; ring
    rw [this, fibZ_nat, show x + 1 + 1 = x + 2 by ring, F_add_two]; ring

theorem g_eq_gN (m x : ℕ) : g m x = gN m x := by
  unfold g gN lucas
  have e1' : ((x : ℤ) + 1 - 1) = ((x : ℕ) : ℤ) := by ring
  have e2 : ((x : ℤ) + 1 + 1) = ((x + 2 : ℕ) : ℤ) := by push_cast; ring
  have e3 : ((x : ℤ) + 3) = ((x + 3 : ℕ) : ℤ) := by push_cast; ring
  rw [e1', e2, e3, fibZ_nat, fibZ_nat, fibZ_nat, fibZ_sub_one]

/-- The reindexed one-sided correlation sum. -/
def Rs (L M : ℕ) : ℤ := ∑ s ∈ range M, cc ((M - s) % 3) L s

def XX (L M : ℕ) : ℤ := F (L + 1) * F (M + 1) + 2 * F L * F (M + 1) - F L * F M

theorem two_Rs (L M : ℕ) : 2 * Rs L M = gN M L - XX L M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    have hL2 := F_add_two L
    match M, ih with
    | 0, _ => simp [Rs, gN, XX]; rw [hL2]; simp [F]; ring
    | 1, _ => simp [Rs, gN, XX, cc, F]
    | 2, _ =>
      simp [Rs, gN, XX, cc, Finset.sum_range_succ, F, Nat.fib_add_two]
      ring
    | M + 3, ih =>
      have h := ih M (by omega)
      have hsplit : Rs L (M + 3) = Rs L M + cc 0 L M + cc 2 L (M + 1) + cc 1 L (M + 2) := by
        unfold Rs
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have : ∑ s ∈ range M, cc ((M + 3 - s) % 3) L s = ∑ s ∈ range M, cc ((M - s) % 3) L s := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs' := Finset.mem_range.mp hs
          congr 1
          rw [show M + 3 - s = (M - s) + 3 by omega, Nat.add_mod_right]
        rw [this]
        simp only [show M + 3 - M = 3 by omega, show M + 3 - (M + 1) = 2 by omega,
          show M + 3 - (M + 2) = 1 by omega]
      have hg : gN (M + 3) L = gN M L := by simp [gN, Nat.add_mod_right]
      rw [hsplit, mul_add, mul_add, mul_add, h, hg]
      have hM2 := F_add_two M
      have hM3 : F (M + 3) = F (M + 1) + F (M + 2) := by
        have := F_add_two (M + 1); rw [show M + 1 + 2 = M + 3 by ring] at this; linarith
      have hM4 : F (M + 4) = F (M + 2) + F (M + 3) := by
        have := F_add_two (M + 2); rw [show M + 2 + 2 = M + 4 by ring] at this; linarith
      rw [cc0, cc1, cc2]
      simp only [XX, show M + 2 + 2 = M + 4 from rfl, show M + 1 + 1 = M + 2 from rfl]
      simp only [hM4, hM3, hM2]
      ring

theorem corr_eq (n : ℕ) (i j : Fin n) :
    ∑ ε ∈ adm n, sgn (ε i) * sgn (ε j) =
      if j.val ≤ i.val then 2 * cc ((i.val - j.val) % 3) j.val (n - 1 - i.val)
      else 2 * cc ((j.val - i.val) % 3) i.val (n - 1 - j.val) := by
  split_ifs with h
  · have hji : j ≤ i := h
    rw [show (∑ ε ∈ adm n, sgn (ε i) * sgn (ε j)) = ∑ ε ∈ adm n, sgn (ε j) * sgn (ε i) from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, pair_corr n j i hji, corr_cc, cc_mod]
  · have hij : i ≤ j := by
      have : i.val ≤ j.val := by omega
      exact this
    rw [pair_corr n i j hij, corr_cc, cc_mod]

theorem W_formula_nat (n : ℕ) (i : Fin n) :
    W n i = 2 * F i.val * F (n - 1 - i.val) + gN (n - 1 - i.val) i.val +
      gN i.val (n - 1 - i.val) := by
  obtain ⟨L, hL⟩ : ∃ L, L = i.val := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = n - 1 - i.val := ⟨_, rfl⟩
  have hn : n = L + M + 1 := by have := i.isLt; omega
  have hW : W n i = ∑ j : Fin n, ∑ ε ∈ adm n, sgn (ε i) * sgn (ε j) := by
    unfold W surplus
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let f : ℕ → ℤ := fun j => if j ≤ L then 2 * cc ((L - j) % 3) j M
    else 2 * cc ((j - L) % 3) L (n - 1 - j)
  have hf : ∀ j : Fin n, ∑ ε ∈ adm n, sgn (ε i) * sgn (ε j) = f j := by
    intro j
    rw [corr_eq]
    simp only [f, ← hL]
    rw [show n - 1 - L = M by omega]
  rw [hW, Finset.sum_congr rfl fun j _ => hf j, Fin.sum_univ_eq_sum_range f n]
  rw [← Finset.sum_range_add_sum_Ico f (show L + 1 ≤ n by omega), Finset.sum_range_succ]
  have hleft : ∑ j ∈ range L, f j = 2 * Rs M L := by
    unfold Rs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    simp only [f, if_pos this.le, cc_symm _ j M]
  have hmid : f L = 2 * cc 0 L M := by simp [f]
  have hright : ∑ j ∈ Ico (L + 1) n, f j = 2 * Rs L M := by
    rw [Finset.sum_Ico_eq_sum_range, show n - (L + 1) = M by omega]
    unfold Rs
    rw [Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    have := Finset.mem_range.mp hs
    simp only [f, if_neg (show ¬ (L + 1 + s ≤ L) by omega)]
    rw [show L + 1 + s - L = M - (M - 1 - s) by omega, show n - 1 - (L + 1 + s) = M - 1 - s by omega]
  rw [hleft, hmid, hright, two_Rs, two_Rs]
  have hcc : cc 0 L M = F (M + 2) * F (L + 1) + F (M + 1) * F L := by simp [cc]
  rw [hcc, ← hL, show n - 1 - L = M by omega]
  simp only [XX]
  rw [F_add_two M]
  ring

theorem W_formula' (n : ℕ) (i : Fin n) :
    W n i = 2 * fibZ i.val * fibZ (n - 1 - i.val) + g (n - 1 - i.val) i.val +
      g i.val (n - 1 - i.val) := by
  rw [W_formula_nat, g_eq_gN, g_eq_gN]
  have : ((n - 1 - i.val : ℕ) : ℤ) = (n : ℤ) - 1 - i.val := by
    have := i.isLt; omega
  rw [show (n : ℤ) - 1 - (i.val : ℤ) = ((n - 1 - i.val : ℕ) : ℤ) by omega, fibZ_nat, fibZ_nat]

/-! ### Lemma 2.2, Lemma 3.1 -/

theorem card_adm' (n : ℕ) (hn : 1 ≤ n) : (adm n).card = 2 * Nat.fib (n + 1) := by
  have h := pair_corr n ⟨0, by omega⟩ ⟨0, by omega⟩ le_rfl
  have hs : ∀ ε ∈ adm n, sgn (ε ⟨0, by omega⟩) * sgn (ε ⟨0, by omega⟩) = 1 := by
    intro ε _; cases ε ⟨0, by omega⟩ <;> simp [sgn]
  rw [Finset.sum_congr rfl hs, corr_cc] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, cc, if_pos] at h
  have h2 : n - 1 - 0 + 2 = n + 1 := by omega
  have h3 : n - 1 - 0 + 1 = n := by omega
  rw [h2, h3] at h
  simp [F] at h
  exact_mod_cast h

theorem matA_cube' :
    matA ^ 2 = !![0, 1; -1, -1] ∧ matA ^ 3 = 1 ∧
      matA.charpoly = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  refine ⟨?_, matA_pow_three, ?_⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [matA, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.charpoly_fin_two]
    simp [matA, Matrix.trace_fin_two, Matrix.det_fin_two]

/-! ### Symmetries (Lemma 2.3) -/

def flip {n : ℕ} (ε : Fin n → Bool) : Fin n → Bool := fun j => !ε j

def rev {n : ℕ} (ε : Fin n → Bool) : Fin n → Bool := fun j => ε j.rev

theorem adm_flip {n : ℕ} (ε : Fin n → Bool) : IsAdmissible (flip ε) ↔ IsAdmissible ε := by
  unfold IsAdmissible flip
  simp only [Bool.not_inj_iff]

theorem surplus_flip {n : ℕ} (ε : Fin n → Bool) : surplus (flip ε) = -surplus ε := by
  unfold surplus flip
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases ε j <;> simp [sgn]

theorem adm_rev {n : ℕ} (ε : Fin n → Bool) : IsAdmissible (rev ε) ↔ IsAdmissible ε := by
  have key : ∀ ε : Fin n → Bool, IsAdmissible ε → IsAdmissible (rev ε) := by
    intro ε h j hj hc
    unfold rev at hc
    have := h ⟨n - 1 - (j.val + 2), by omega⟩ (by simp; omega)
    apply this
    have e0 : (⟨j.val + 2, hj⟩ : Fin n).rev = ⟨n - 1 - (j.val + 2), by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have e1 : (⟨j.val + 1, by omega⟩ : Fin n).rev = ⟨n - 1 - (j.val + 2) + 1, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    have e2 : j.rev = ⟨n - 1 - (j.val + 2) + 2, by omega⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [e0, e1, e2] at hc
    exact ⟨hc.2.symm, hc.1.symm⟩
  constructor
  · intro h
    have := key _ h
    have e : rev (rev ε) = ε := by funext j; simp [rev]
    rwa [e] at this
  · exact key ε

theorem surplus_rev {n : ℕ} (ε : Fin n → Bool) : surplus (rev ε) = surplus ε := by
  unfold surplus rev
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun _ => rfl)

theorem flip_mem_adm {n : ℕ} {ε : Fin n → Bool} : flip ε ∈ adm n ↔ ε ∈ adm n := by
  simp [adm, adm_flip]

theorem rev_mem_adm {n : ℕ} {ε : Fin n → Bool} : rev ε ∈ adm n ↔ ε ∈ adm n := by
  simp [adm, adm_rev]

theorem flip_flip {n : ℕ} (ε : Fin n → Bool) : flip (flip ε) = ε := by
  funext j; simp [flip]

theorem rev_rev {n : ℕ} (ε : Fin n → Bool) : rev (rev ε) = ε := by
  funext j; simp [rev]

theorem Dw_rev (w : ℕ → ℝ) (n : ℕ) (i : Fin n) : Dw w n i = Dw w n i.rev := by
  unfold Dw keys
  refine Finset.sum_nbij' rev rev ?_ ?_ (fun ε _ => rev_rev ε) (fun ε _ => rev_rev ε) ?_
  · intro ε hε
    simp only [Finset.mem_filter] at hε ⊢
    exact ⟨rev_mem_adm.mpr hε.1, by rw [surplus_rev]; exact hε.2⟩
  · intro ε hε
    simp only [Finset.mem_filter] at hε ⊢
    exact ⟨rev_mem_adm.mpr hε.1, by rw [surplus_rev]; exact hε.2⟩
  · intro ε _
    simp [rev, surplus_rev]

theorem two_sum_keys (n : ℕ) (i : Fin n) :
    2 * ∑ ε ∈ keys n, surplus ε * sgn (ε i) = W n i := by
  unfold W
  have hsplit : ∑ ε ∈ adm n, surplus ε * sgn (ε i) =
      ∑ ε ∈ keys n, surplus ε * sgn (ε i) +
        ∑ ε ∈ (adm n).filter (fun ε => ¬ 0 < surplus ε), surplus ε * sgn (ε i) := by
    unfold keys; rw [Finset.sum_filter_add_sum_filter_not]
  have hneg : ∑ ε ∈ (adm n).filter (fun ε => ¬ 0 < surplus ε), surplus ε * sgn (ε i) =
      ∑ ε ∈ keys n, surplus ε * sgn (ε i) := by
    have h0 : ∑ ε ∈ (adm n).filter (fun ε => ¬ 0 < surplus ε), surplus ε * sgn (ε i) =
        ∑ ε ∈ (adm n).filter (fun ε => surplus ε < 0), surplus ε * sgn (ε i) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ε _ => ?_
      by_cases h1 : surplus ε < 0
      · rw [if_pos (by omega), if_pos h1]
      · by_cases h2 : 0 < surplus ε
        · rw [if_neg (by omega), if_neg h1]
        · rw [if_pos h2, if_neg h1, show surplus ε = 0 by omega]; simp
    rw [h0]
    unfold keys
    refine Finset.sum_nbij' flip flip ?_ ?_ (fun ε _ => flip_flip ε) (fun ε _ => flip_flip ε) ?_
    · intro ε hε
      simp only [Finset.mem_filter] at hε ⊢
      exact ⟨flip_mem_adm.mpr hε.1, by rw [surplus_flip]; omega⟩
    · intro ε hε
      simp only [Finset.mem_filter] at hε ⊢
      exact ⟨flip_mem_adm.mpr hε.1, by rw [surplus_flip]; omega⟩
    · intro ε _
      rw [surplus_flip]
      simp only [flip]
      cases ε i <;> simp [sgn]
  rw [hsplit, hneg]; ring

theorem symmetries' (n : ℕ) :
    (∀ ε ∈ adm n, (fun j => !ε j) ∈ adm n ∧ surplus (fun j => !ε j) = -surplus ε) ∧
    (∀ ε ∈ adm n, (fun j => ε j.rev) ∈ adm n ∧ surplus (fun j => ε j.rev) = surplus ε) ∧
    (∀ (w : ℕ → ℝ) (i : Fin n), Dw w n i = Dw w n i.rev) ∧
    (∀ i : Fin n, 2 * ∑ ε ∈ keys n, surplus ε * sgn (ε i) = W n i) := by
  refine ⟨fun ε hε => ⟨flip_mem_adm.mpr hε, surplus_flip ε⟩,
    fun ε hε => ⟨rev_mem_adm.mpr hε, surplus_rev ε⟩, fun w i => Dw_rev w n i, two_sum_keys n⟩

/-! ### Optimal strategies from signs -/

theorem score_eq (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool) :
    2 * score w n s = n * ∑ ε ∈ keys n, w (surplus ε).toNat +
      ∑ i, (sgn (s i) : ℝ) * Dw w n i := by
  unfold score Dw
  have hcard : ∀ ε : Fin n → Bool, (2 : ℝ) * ((univ.filter fun i => s i = ε i).card : ℝ) =
      n + ∑ i, (sgn (s i) : ℝ) * sgn (ε i) := by
    intro ε
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    have : (n : ℝ) = ∑ _i : Fin n, (1 : ℝ) := by simp
    rw [this, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases s i <;> cases ε i <;> simp [sgn] <;> norm_num
  have h2 : ∑ i, (sgn (s i) : ℝ) * ∑ ε ∈ keys n, w (surplus ε).toNat * (sgn (ε i) : ℝ) =
      ∑ ε ∈ keys n, w (surplus ε).toNat * ∑ i, (sgn (s i) : ℝ) * sgn (ε i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun i _ => by ring
  rw [h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [show (2 : ℝ) * (w (surplus ε).toNat * ((univ.filter fun i => s i = ε i).card : ℝ)) =
    w (surplus ε).toNat * (2 * ((univ.filter fun i => s i = ε i).card : ℝ)) by ring, hcard ε]
  ring

theorem unique_optimal_of_signs (w : ℕ → ℝ) (n : ℕ) (s : Fin n → Bool)
    (h : ∀ i, (s i = true → 0 < Dw w n i) ∧ (s i = false → Dw w n i < 0)) :
    IsUniqueOptimal w n s := by
  intro t ht
  have hs := score_eq w n s
  have ht' := score_eq w n t
  have hpos : ∀ i, (sgn (t i) : ℝ) * Dw w n i ≤ (sgn (s i) : ℝ) * Dw w n i := by
    intro i
    rcases h i with ⟨h1, h2⟩
    cases hsi : s i <;> cases hti : t i <;> simp [sgn, hsi] at h1 h2 ⊢ <;> linarith
  obtain ⟨k, hk⟩ : ∃ k, t k ≠ s k := by
    by_contra hc
    exact ht (funext fun k => by by_contra hk; exact hc ⟨k, hk⟩)
  have hstrict : (sgn (t k) : ℝ) * Dw w n k < (sgn (s k) : ℝ) * Dw w n k := by
    rcases h k with ⟨h1, h2⟩
    cases hsk : s k <;> cases htk : t k <;> simp [sgn, hsk, htk] at h1 h2 hk ⊢ <;> linarith
  have : ∑ i, (sgn (t i) : ℝ) * Dw w n i < ∑ i, (sgn (s i) : ℝ) * Dw w n i :=
    Finset.sum_lt_sum (fun i _ => hpos i) ⟨k, Finset.mem_univ k, hstrict⟩
  linarith

/-! ### Theorem 5.1 and Corollary 5.2 -/

theorem F_nonneg (k : ℕ) : 0 ≤ F k := by simp [F]

theorem F_mono {a b : ℕ} (h : a ≤ b) : F a ≤ F b := by
  simp only [F]; exact_mod_cast Nat.fib_mono h

theorem F_succ_le_two (x : ℕ) (hx : 1 ≤ x) : F (x + 1) ≤ 2 * F x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have := F_add_two y
  have := F_mono (show y ≤ y + 1 by omega)
  rw [show y + 1 + 1 = y + 2 by ring]; linarith

theorem F_add_three (x : ℕ) : F (x + 3) = F x + 2 * F (x + 1) := by
  have h1 := F_add_two x
  have h2 := F_add_two (x + 1)
  rw [show x + 1 + 2 = x + 3 by ring, show x + 1 + 1 = x + 2 by ring] at h2
  linarith

theorem gN_ge (m x : ℕ) : -F (x + 3) ≤ gN m x := by
  unfold gN
  have := F_nonneg x; have := F_nonneg (x + 2); have := F_nonneg (x + 3)
  have := F_mono (show x ≤ x + 1 by omega)
  split_ifs <;> linarith

theorem gN_le (m x : ℕ) : gN m x ≤ F x + F (x + 2) := by
  unfold gN
  have := F_nonneg x; have := F_nonneg (x + 2); have := F_nonneg (x + 3)
  have := F_mono (show x + 1 ≤ x + 2 by omega)
  split_ifs <;> linarith

def Wlm (L M : ℕ) : ℤ := 2 * F L * F M + gN M L + gN L M

theorem Wlm_symm (L M : ℕ) : Wlm L M = Wlm M L := by unfold Wlm; ring

theorem gN_mod0 (m x : ℕ) (h : m % 3 = 0) : gN m x = F x + F (x + 2) := by simp [gN, h]
theorem gN_mod1 (m x : ℕ) (h : m % 3 = 1) : gN m x = F (x + 1) - F x := by simp [gN, h]
theorem gN_mod2 (m x : ℕ) (h : m % 3 = 2) : gN m x = -F (x + 3) := by simp [gN, h]

theorem Wlm_sign (L M : ℕ) (hLM : L ≤ M) (h6 : 6 ≤ L + M) :
    (L = 2 → Wlm L M < 0) ∧ (L ≠ 2 → 0 < Wlm L M) := by
  have hF : ∀ k, F k = (Nat.fib k : ℤ) := fun _ => rfl
  have f0 : F 0 = 0 := by simp [F]
  have f1 : F 1 = 1 := by simp [F]
  have f2 : F 2 = 1 := by simp [F, Nat.fib_add_two]
  have f3 : F 3 = 2 := by simp [F, Nat.fib_add_two]
  have f4 : F 4 = 3 := by simp [F, Nat.fib_add_two]
  have f5 : F 5 = 5 := by simp [F, Nat.fib_add_two]
  have f6 : F 6 = 8 := by simp [F, Nat.fib_add_two]
  have f7 : F 7 = 13 := by simp [F, Nat.fib_add_two]
  have f8 : F 8 = 21 := by simp [F, Nat.fib_add_two]
  have hM3 := F_add_three M
  have hM2 := F_add_two M
  have hMm := F_mono (show M ≤ M + 1 by omega)
  have hMge : 3 ≤ M := by omega
  have hFM2 : 2 ≤ F M := by have := F_mono hMge; linarith
  unfold Wlm
  have hgM := gN_ge M L
  have hgM' := gN_le M L
  constructor
  · rintro rfl
    rw [gN_mod2 2 M (by norm_num)]
    have hM4 : 4 ≤ M := by omega
    have : 5 ≤ F (M + 1) := by have := F_mono (show 5 ≤ M + 1 by omega); linarith
    simp only [show (2 : ℕ) + 2 = 4 from rfl] at hgM'
    rw [f2, f4] at hgM'
    rw [f2]
    nlinarith
  · intro hL2
    rcases (show L = 0 ∨ L = 1 ∨ L = 3 ∨ L = 4 ∨ L = 5 ∨ 6 ≤ L by omega) with
      rfl | rfl | rfl | rfl | rfl | hL
    · rw [gN_mod0 0 M (by norm_num)]
      simp only [show (0 : ℕ) + 3 = 3 from rfl] at hgM
      rw [f0]; rw [f3] at hgM
      nlinarith
    · rw [gN_mod1 1 M (by norm_num)]
      simp only [show (1 : ℕ) + 3 = 4 from rfl] at hgM
      rw [f1]; rw [f4] at hgM
      nlinarith
    · rw [gN_mod0 3 M (by norm_num)]
      simp only [show (3 : ℕ) + 3 = 6 from rfl] at hgM
      rw [f3]; rw [f6] at hgM
      have := F_nonneg (M + 2)
      nlinarith
    · rw [gN_mod1 4 M (by norm_num)]
      simp only [show (4 : ℕ) + 3 = 7 from rfl] at hgM
      have hM4 : 4 ≤ M := by omega
      have : 3 ≤ F M := by have := F_mono hM4; linarith
      rw [f4]; rw [f7] at hgM
      nlinarith
    · rw [gN_mod2 5 M (by norm_num)]
      simp only [show (5 : ℕ) + 3 = 8 from rfl] at hgM
      have hM5 : 5 ≤ M := by omega
      have : 5 ≤ F M := by have := F_mono hM5; linarith
      rw [f5]; rw [f8] at hgM
      have := F_succ_le_two M (by omega)
      nlinarith
    · have hgL := gN_ge L M
      have hLa : 8 ≤ F L := by have := F_mono hL; linarith
      have hMa : 8 ≤ F M := by have := F_mono (show 6 ≤ M by omega); linarith
      have hL3 := F_add_three L
      have hL1 := F_succ_le_two L (by omega)
      have hM1 := F_succ_le_two M (by omega)
      nlinarith

theorem W_eq_Wlm (n : ℕ) (i : Fin n) : W n i = Wlm i.val (n - 1 - i.val) := by
  rw [W_formula_nat]; unfold Wlm; ring

theorem W_sign' (n : ℕ) (hn : 7 ≤ n) (i : Fin n) :
    ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧ (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i) := by
  rw [W_eq_Wlm]
  have hi := i.isLt
  by_cases hLM : i.val ≤ n - 1 - i.val
  · have := Wlm_sign i.val (n - 1 - i.val) hLM (by omega)
    constructor
    · rintro (h | h)
      · exact this.1 h
      · omega
    · intro h; exact this.2 (by omega)
  · rw [Wlm_symm]
    have := Wlm_sign (n - 1 - i.val) i.val (by omega) (by omega)
    constructor
    · rintro (h | h)
      · omega
      · exact this.1 (by omega)
    · intro h; exact this.2 (by omega)

theorem Dw_id (n : ℕ) (i : Fin n) : Dw (fun d => (d : ℝ)) n i = (W n i : ℝ) / 2 := by
  rw [← two_sum_keys]
  unfold Dw
  push_cast
  rw [mul_comm, mul_div_assoc, div_self (two_ne_zero), mul_one]
  refine Finset.sum_congr rfl fun ε hε => ?_
  have hpos : 0 < surplus ε := (Finset.mem_filter.mp hε).2
  congr 1
  have : ((surplus ε).toNat : ℤ) = surplus ε := Int.toNat_of_nonneg hpos.le
  exact_mod_cast this

theorem pattern_true_iff (n : ℕ) (i : Fin n) :
    pattern n i = true ↔ ¬ (i.val = 2 ∨ i.val + 3 = n) := by
  simp [pattern]

theorem proportional_optimal' (n : ℕ) (hn : 7 ≤ n) :
    IsUniqueOptimal (fun d => (d : ℝ)) n (pattern n) := by
  apply unique_optimal_of_signs
  intro i
  have hW := W_sign' n hn i
  constructor
  · intro h
    rw [Dw_id]
    have := hW.2 ((pattern_true_iff n i).mp h)
    have : (0 : ℝ) < W n i := by exact_mod_cast this
    linarith
  · intro h
    rw [Dw_id]
    have h' : (i.val = 2 ∨ i.val + 3 = n) := by
      by_contra hc
      have := (pattern_true_iff n i).mpr hc
      rw [h] at this; exact absurd this (by simp)
    have := hW.1 h'
    have : (W n i : ℝ) < 0 := by exact_mod_cast this
    linarith

/-! ### Exact small cases (kernel computation, `decide +kernel`) -/

theorem Dw_one (n : ℕ) (i : Fin n) : Dw (fun _ => 1) n i = (D n i : ℝ) := by
  unfold Dw D; push_cast; simp

theorem D11_vals : ∀ i : Fin 11, D 11 i = ![52, 22, -10, 22, 16, 4, 16, 22, -10, 22, 52] i := by
  decide +kernel

theorem example_n11' :
    (List.finRange 11).map (W 11) = [200, 92, -52, 100, 64, 8, 64, 100, -52, 92, 200] ∧
    (keys 11).card = 144 ∧
    (List.finRange 11).map (fun i => ((keys 11).filter (fun ε => ε i = true)).card) =
      [98, 83, 67, 83, 80, 74, 80, 83, 67, 83, 98] ∧
    IsUniqueOptimal (fun _ => 1) 11 (pattern 11) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  apply unique_optimal_of_signs
  intro i
  rw [Dw_one, D11_vals]
  fin_cases i <;> norm_num [pattern]

theorem small_ties' :
    W 4 1 = 0 ∧ W 4 2 = 0 ∧ W 6 2 = 0 ∧ W 6 3 = 0 ∧
    D 4 1 = 0 ∧ D 4 2 = 0 ∧ D 6 2 = 0 ∧ D 6 3 = 0 := by
  decide +kernel

/-! ### The Laurent polynomial `H` (Lemma 6.1, Theorem 6.2) -/

theorem sgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem surplus_abs_le {n : ℕ} (ε : Fin n → Bool) : |surplus ε| ≤ n := by
  unfold surplus
  calc |∑ j, sgn (ε j)| ≤ ∑ j, |sgn (ε j)| := Finset.abs_sum_le_sum_abs _ _
    _ = n := by simp [sgn_abs]

theorem surplus_eq {n : ℕ} (ε : Fin n → Bool) :
    surplus ε = 2 * ∑ j, (if ε j then (1 : ℤ) else 0) - n := by
  unfold surplus
  rw [Finset.mul_sum]
  have : ∀ j, sgn (ε j) = 2 * (if ε j then (1 : ℤ) else 0) - 1 := fun j => by
    cases ε j <;> simp [sgn]
  simp only [this, Finset.sum_sub_distrib]
  simp

theorem surplus_parity {n : ℕ} (ε : Fin n → Bool) : (surplus ε + n) % 2 = 0 := by
  rw [surplus_eq]; omega

theorem gcoef_zero_of_abs (n : ℕ) (i : Fin n) (k : ℤ) (hk : (n : ℤ) < |k|) : gcoef n i k = 0 := by
  unfold gcoef
  refine Finset.sum_eq_zero fun ε hε => ?_
  have h1 := (Finset.mem_filter.mp hε).2
  have h2 := surplus_abs_le ε
  rw [h1] at h2; omega

theorem gcoef_zero_of_parity (n : ℕ) (i : Fin n) (k : ℤ) (hk : (k + n) % 2 ≠ 0) :
    gcoef n i k = 0 := by
  unfold gcoef
  refine Finset.sum_eq_zero fun ε hε => ?_
  have h1 := (Finset.mem_filter.mp hε).2
  have h2 := surplus_parity ε
  rw [h1] at h2; omega

section H

variable {n : ℕ} {i : Fin n} {h : ℤ → ℤ}

theorem tele (hh : IsH n i h) (m : ℤ) (t : ℕ) :
    h m = ∑ j ∈ range t, gcoef n i (m + 1 + 2 * j) + h (m + 2 * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e := hh.2.2 (m + 1 + 2 * t)
    have e1 : m + 1 + 2 * (t : ℤ) - 1 = m + 2 * t := by ring
    have e2 : m + 1 + 2 * (t : ℤ) + 1 = m + 2 * ((t + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2] at e
    rw [Finset.sum_range_succ]
    linarith

theorem h_eq_sum (hh : IsH n i h) (m : ℤ) (t : ℕ) (ht : (hh.1.choose : ℤ) < m + 2 * t) :
    h m = ∑ j ∈ range t, gcoef n i (m + 1 + 2 * j) := by
  rw [tele hh m t, hh.1.choose_spec (m + 2 * t) (lt_of_lt_of_le ht (le_abs_self _)), add_zero]

theorem h_zero_ge (hh : IsH n i h) (m : ℤ) (hm : (n : ℤ) ≤ m) : h m = 0 := by
  rw [h_eq_sum hh m (hh.1.choose + 1) (by push_cast; omega)]
  refine Finset.sum_eq_zero fun j _ => gcoef_zero_of_abs n i _ ?_
  rw [abs_of_nonneg (by omega)]; omega

theorem h_zero_parity (hh : IsH n i h) (m : ℤ) (hm : (m + n + 1) % 2 ≠ 0) : h m = 0 := by
  have := neg_abs_le m
  have := abs_nonneg m
  rw [h_eq_sum hh m (hh.1.choose + 1 + m.natAbs) (by push_cast; omega)]
  refine Finset.sum_eq_zero fun j _ => gcoef_zero_of_parity n i _ ?_
  omega

end H

/-- Summation by parts on `[1, m]`. -/
theorem sum_parts (H : ℤ → ℝ) (w : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ Icc 1 m, w d * (H ((d : ℤ) - 1) - H ((d : ℤ) + 1)) =
      ∑ k ∈ range (m + 1), H k * (w (k + 1) - if 2 ≤ k then w (k - 1) else 0) -
        H m * w (m + 1) - H ((m : ℤ) + 1) * w m := by
  induction m, hm using Nat.le_induction with
  | base => simp [Finset.sum_range_succ]; ring
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ _ (m + 1)]
    have h2 : 2 ≤ m + 1 := by omega
    simp only [h2, if_true, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have a1 : (m : ℤ) + 1 - 1 = m := by ring
    have a2 : (m : ℤ) + 1 + 1 = (m : ℤ) + 1 + 1 := rfl
    rw [a1]
    ring

/-- `Dᵂ` grouped by surplus. -/
theorem Dw_group (w : ℕ → ℝ) (n : ℕ) (i : Fin n) :
    Dw w n i = ∑ d ∈ Icc 1 n, w d * (gcoef n i d : ℝ) := by
  unfold Dw
  rw [← Finset.sum_fiberwise_of_maps_to (s := keys n) (t := Icc 1 n) (g := fun ε => (surplus ε).toNat)]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    unfold gcoef
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ fun ε hε => ?_
    · ext ε
      simp only [keys, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
    · have := (Finset.mem_filter.mp hε).2
      rw [this, Int.toNat_natCast]
  · intro ε hε
    have h1 := (Finset.mem_filter.mp hε).2
    have h2 := surplus_abs_le ε
    rw [abs_le] at h2
    simp only [Finset.mem_Icc]; omega

theorem D_via_H_1 (n : ℕ) (i : Fin n) (h : ℤ → ℤ) (hh : IsH n i h) (w : ℕ → ℝ) :
    Dw w n i = ∑ k ∈ range (n + 1), (h k : ℝ) * (w (k + 1) - if 2 ≤ k then w (k - 1) else 0) := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  rw [Dw_group]
  have : ∀ d ∈ Icc 1 n, w d * (gcoef n i d : ℝ) =
      w d * ((fun k : ℤ => (h k : ℝ)) ((d : ℤ) - 1) - (fun k : ℤ => (h k : ℝ)) ((d : ℤ) + 1)) := by
    intro d _
    rw [hh.2.2 d]; push_cast; ring
  rw [Finset.sum_congr rfl this, sum_parts (fun k : ℤ => (h k : ℝ)) w n hn]
  simp only [h_zero_ge hh n le_rfl, h_zero_ge hh ((n : ℤ) + 1) (by omega)]
  simp

theorem sym_sum (H : ℤ → ℝ) (hs : ∀ k, H (-k) = H k) (m : ℕ) :
    ∑ k ∈ Icc (-(m : ℤ)) m, H k = H 0 + 2 * ∑ k ∈ range m, H (k + 1) := by
  have e : ∑ k ∈ Icc (-(m : ℤ)) m, H k = ∑ j ∈ range (2 * m + 1), H ((j : ℤ) - m) := by
    refine Finset.sum_bij' (fun k _ => (k + m).toNat) (fun j _ => (j : ℤ) - m) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    · intro j hj; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; congr 1; omega
  rw [e]
  clear e
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ', Finset.sum_range_succ _ m]
    have e1 : ∀ j : ℕ, H (((j + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) = H ((j : ℤ) - m) := fun j => by
      congr 1; push_cast; ring
    simp only [e1]
    rw [ih]
    have e2 : H (((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) = H ((m : ℤ) + 1) := by
      rw [← hs]; congr 1
    have e3 : H (((2 * m + 1 : ℕ) : ℤ) - (m : ℤ)) = H ((m : ℤ) + 1) := by
      congr 1; push_cast; ring
    rw [e2, e3]; ring

theorem D_via_H' (n : ℕ) (i : Fin n) (h : ℤ → ℤ) (hh : IsH n i h) :
    (∀ w : ℕ → ℝ, Dw w n i = ∑ k ∈ range (n + 1), (h k : ℝ) *
      (w (k + 1) - if 2 ≤ k then w (k - 1) else 0)) ∧
    D n i = h (if n % 2 = 0 then 1 else 0) ∧
    W n i = 2 * ∑ k ∈ Icc (-(n : ℤ)) n, h k := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨D_via_H_1 _ i h hh, ?_, ?_⟩
  · have := D_via_H_1 _ i h hh (fun _ => 1)
    rw [Dw_one, Finset.sum_range_succ', Finset.sum_range_succ'] at this
    have z : ∀ k ∈ range m, ((h ((k + 1 + 1 : ℕ) : ℤ)) : ℝ) *
        ((1 : ℝ) - if 2 ≤ k + 1 + 1 then 1 else 0) = 0 := fun k _ => by simp
    rw [Finset.sum_eq_zero z] at this
    norm_num at this
    split_ifs with hp
    · have : h 0 = 0 := h_zero_parity hh 0 (by push_cast; omega)
      simp_all
    · have : h 1 = 0 := h_zero_parity hh 1 (by push_cast; omega)
      simp_all
  · have := D_via_H_1 _ i h hh (fun d => (d : ℝ))
    rw [Dw_id] at this
    have hs : ∀ k, ((fun k => (h k : ℝ)) (-k)) = (fun k => (h k : ℝ)) k := fun k => by
      simp [hh.2.1 k]
    have S := sym_sum (fun k => (h k : ℝ)) hs (m + 1)
    have T : ∑ k ∈ range (m + 1 + 1), (h k : ℝ) *
        (((k + 1 : ℕ) : ℝ) - if 2 ≤ k then ((k - 1 : ℕ) : ℝ) else 0) =
        (h 0 : ℝ) + 2 * ∑ k ∈ range (m + 1), (h ((k : ℤ) + 1) : ℝ) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      have : ∀ k ∈ range (m + 1), (h ((k + 1 : ℕ) : ℤ) : ℝ) *
          (((k + 1 + 1 : ℕ) : ℝ) - if 2 ≤ k + 1 then ((k + 1 - 1 : ℕ) : ℝ) else 0) =
          2 * (h ((k : ℤ) + 1) : ℝ) := fun k _ => by
        split_ifs with hk
        · simp only [Nat.add_sub_cancel]; push_cast; ring
        · have : k = 0 := by omega
          subst this; norm_num; ring
      rw [Finset.sum_congr rfl this]; simp; ring
    have : (W (m + 1) i : ℝ) = 2 * ∑ k ∈ Icc (-((m + 1 : ℕ) : ℤ)) (m + 1 : ℕ), (h k : ℝ) := by
      rw [S]; linarith
    exact_mod_cast this

theorem gcoef_neg (n : ℕ) (i : Fin n) (k : ℤ) : gcoef n i (-k) = -gcoef n i k := by
  unfold gcoef
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' flip flip ?_ ?_ (fun ε _ => flip_flip ε) (fun ε _ => flip_flip ε) ?_
  · intro ε hε
    simp only [Finset.mem_filter] at hε ⊢
    exact ⟨flip_mem_adm.mpr hε.1, by rw [surplus_flip, hε.2]; ring⟩
  · intro ε hε
    simp only [Finset.mem_filter] at hε ⊢
    exact ⟨flip_mem_adm.mpr hε.1, by rw [surplus_flip, hε.2]⟩
  · intro ε _
    cases h : ε i <;> simp [flip, sgn, h]

/-- The coefficient function of `Hᵢ`. -/
def hdef (n : ℕ) (i : Fin n) (k : ℤ) : ℤ := ∑ j ∈ range (n + 1), gcoef n i (|k| + 1 + 2 * j)

theorem hdef_rec (n : ℕ) (i : Fin n) (k : ℤ) (hk : 1 ≤ k) :
    gcoef n i k = hdef n i (k - 1) - hdef n i (k + 1) := by
  unfold hdef
  rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
  rw [Finset.sum_range_succ', Finset.sum_range_succ _ n]
  have last : gcoef n i (k + 1 + 1 + 2 * (n : ℤ)) = 0 :=
    gcoef_zero_of_abs n i _ (by rw [abs_of_nonneg (by omega)]; omega)
  have shift : ∀ j ∈ range n, gcoef n i (k - 1 + 1 + 2 * ((j + 1 : ℕ) : ℤ)) =
      gcoef n i (k + 1 + 1 + 2 * (j : ℤ)) := fun j _ => by congr 1; push_cast; ring
  rw [Finset.sum_congr rfl shift, last]
  have e0 : k - 1 + 1 + 2 * ((0 : ℕ) : ℤ) = k := by push_cast; ring
  rw [e0]; ring

theorem hdef_isH (n : ℕ) (i : Fin n) : IsH n i (hdef n i) := by
  refine ⟨⟨n, fun k hk => ?_⟩, fun k => by simp [hdef], fun k => ?_⟩
  · unfold hdef
    refine Finset.sum_eq_zero fun j _ => gcoef_zero_of_abs n i _ ?_
    rw [abs_of_nonneg (by positivity)]; omega
  · rcases lt_trichotomy k 0 with hk | rfl | hk
    · have := hdef_rec n i (-k) (by omega)
      rw [gcoef_neg] at this
      have a1 : hdef n i (-k - 1) = hdef n i (k + 1) := by
        unfold hdef; rw [show -k - 1 = -(k + 1) by ring, abs_neg]
      have a2 : hdef n i (-k + 1) = hdef n i (k - 1) := by
        unfold hdef; rw [show -k + 1 = -(k - 1) by ring, abs_neg]
      rw [a1, a2] at this; linarith
    · have z : gcoef n i 0 = 0 := by have := gcoef_neg n i 0; simp at this; omega
      rw [z]; unfold hdef; simp
    · exact hdef_rec n i k (by omega)

theorem IsH_unique {n : ℕ} {i : Fin n} {h₁ h₂ : ℤ → ℤ} (hh₁ : IsH n i h₁) (hh₂ : IsH n i h₂) :
    h₁ = h₂ := by
  funext m
  have := neg_abs_le m
  have := abs_nonneg m
  rw [h_eq_sum hh₁ m (hh₁.1.choose + hh₂.1.choose + 1 + m.natAbs) (by push_cast; omega),
    h_eq_sum hh₂ m (hh₁.1.choose + hh₂.1.choose + 1 + m.natAbs) (by push_cast; omega)]

theorem H_exists' (n : ℕ) (i : Fin n) :
    (∃! h : ℤ → ℤ, IsH n i h) ∧ ∀ h, IsH n i h → ∀ k, h k ≠ 0 → (k + n + 1) % 2 = 0 := by
  refine ⟨⟨hdef n i, hdef_isH n i, fun h hh => IsH_unique hh (hdef_isH n i)⟩, ?_⟩
  intro h hh k hk
  by_contra hc
  exact hk (h_zero_parity hh k hc)

theorem hdef_filter (n : ℕ) (i : Fin n) (k : ℤ) (hk : 0 ≤ k) :
    hdef n i k = ∑ ε ∈ (adm n).filter (fun ε => k < surplus ε ∧ (surplus ε - k - 1) % 2 = 0),
      sgn (ε i) := by
  unfold hdef gcoef
  rw [abs_of_nonneg hk]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := range (n + 1))
    (g := fun ε => ((surplus ε - k - 1) / 2).toNat)]
  · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext ε
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega, by omega⟩, by omega⟩
  · intro ε hε
    have h1 := (Finset.mem_filter.mp hε).2
    have h2 := surplus_abs_le ε
    rw [abs_le] at h2
    simp only [Finset.mem_range]; omega

/-- Table of Example 6.3 (nonnegative indices `0..10`). -/
def tab63 (i : Fin 6) (k : Fin 11) : ℤ :=
  if k.val = 0 then ![52, 22, -10, 22, 16, 4] i
  else if k.val = 2 then ![23, 11, -7, 13, 7, 1] i
  else if k.val = 4 then ![1, 1, -1, 1, 1, -1] i else 0

theorem ex63_vals : ∀ i : Fin 6, ∀ k : Fin 11,
    ∑ ε ∈ (adm 11).filter (fun ε => (k : ℤ) < surplus ε ∧ (surplus ε - k - 1) % 2 = 0),
      sgn (ε (Fin.castLE (by norm_num) i)) = tab63 i k := by
  decide +kernel

theorem example_6_3' (i : Fin 6) (h : ℤ → ℤ) (hh : IsH 11 (Fin.castLE (by norm_num) i) h) :
    ![h 0, h 2, h 4] =
      (![![52, 23, 1], ![22, 11, 1], ![-10, -7, -1], ![22, 13, 1], ![16, 7, 1], ![4, 1, -1]] i) ∧
    ∀ k : ℤ, 0 ≤ k → k ≠ 0 → k ≠ 2 → k ≠ 4 → h k = 0 := by
  have e := IsH_unique hh (hdef_isH 11 _)
  subst e
  have v : ∀ k : Fin 11, hdef 11 (Fin.castLE (by norm_num) i) k = tab63 i k := fun k => by
    rw [hdef_filter _ _ _ (by positivity)]; exact ex63_vals i k
  refine ⟨?_, fun k hk0 h0 h2 h4 => ?_⟩
  · have a := v 0; have b := v 2; have c := v 4
    simp only [Fin.val_zero, Nat.cast_zero] at a
    simp only [show ((2 : Fin 11) : ℤ) = 2 from rfl] at b
    simp only [show ((4 : Fin 11) : ℤ) = 4 from rfl] at c
    rw [a, b, c]
    fin_cases i <;> rfl
  · rcases lt_or_ge k 11 with hk | hk
    · have := v ⟨k.toNat, by omega⟩
      simp only at this
      rw [Int.toNat_of_nonneg hk0] at this
      rw [this, tab63]
      simp only
      have : k.toNat ≠ 0 := by omega
      have : k.toNat ≠ 2 := by omega
      have : k.toNat ≠ 4 := by omega
      simp [*]
    · exact h_zero_ge (hdef_isH 11 _) k (by push_cast; omega)

/-! ### Remark 3.3 -/

theorem phi_sq : phi ^ 2 = phi + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold phi; linear_combination h5 / 4

theorem sqrt5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

theorem phi_inv : phi⁻¹ = phi - 1 := by
  exact inv_eq_of_mul_eq_one_right (by linear_combination phi_sq)

/-- One residue class of a period-three geometric series. -/
theorem hasSum_class (r c : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (j : ℕ) (hj : j < 3) :
    HasSum (fun t : ℕ => if t % 3 = j then c * r ^ (t + 1) else 0)
      (c * r ^ (j + 1) * (1 - r ^ 3)⁻¹) := by
  have g := (hasSum_geometric_of_lt_one (pow_nonneg h0 3) (pow_lt_one₀ h0 h1 (by norm_num))).mul_left
    (c * r ^ (j + 1))
  have inj : Function.Injective (fun s : ℕ => 3 * s + j) := fun a b h => by simp at h; omega
  have hz : ∀ x ∉ Set.range (fun s : ℕ => 3 * s + j),
      (fun t : ℕ => if t % 3 = j then c * r ^ (t + 1) else 0) x = 0 := by
    intro x hx
    simp only
    rw [if_neg]
    intro hc; exact hx ⟨x / 3, by simp only; omega⟩
  rw [← inj.hasSum_iff hz]
  have e : ((fun t : ℕ => if t % 3 = j then c * r ^ (t + 1) else 0) ∘ fun s : ℕ => 3 * s + j) =
      fun i => c * r ^ (j + 1) * (r ^ 3) ^ i := by
    funext s
    simp only [Function.comp_apply]
    rw [if_pos (by omega), ← pow_mul, mul_assoc, ← pow_add]
    congr 2; ring
  rw [e]; exact g

theorem remark_3_3' :
    HasSum (fun t : ℕ => phi⁻¹ ^ (t + 1) *
        (if (t + 1) % 3 = 0 then phi ^ 2 + 1 else if (t + 1) % 3 = 1 then -phi ^ 2 else -1))
      (-3 / 2) ∧
    (phi ^ 2 + 1) + 2 * (-3 / 2 : ℝ) = phi⁻¹ := by
  have hb := sqrt5_bounds
  set r := phi⁻¹ with hr
  have rv : r = phi - 1 := phi_inv
  have r0 : 0 ≤ r := by rw [rv]; unfold phi; linarith
  have r1 : r < 1 := by rw [rv]; unfold phi; linarith
  refine ⟨?_, by rw [rv, phi_sq]; ring⟩
  have s := ((hasSum_class r (-phi ^ 2) r0 r1 0 (by norm_num)).add
    (hasSum_class r (-1) r0 r1 1 (by norm_num))).add (hasSum_class r (phi ^ 2 + 1) r0 r1 2 (by norm_num))
  convert s using 1
  · funext t
    have : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases this with h | h | h
    · rw [if_neg (by omega), if_pos (by omega), if_pos h, if_neg (by omega), if_neg (by omega)]; ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h, if_neg (by omega)]; ring
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos h]; ring
  · have den : (1 - r ^ 3) ≠ 0 := by
      have : r ^ 3 < 1 := pow_lt_one₀ r0 r1 (by norm_num)
      linarith
    rw [← add_mul, ← add_mul, eq_mul_inv_iff_mul_eq₀ den, rv]
    linear_combination (-(-1 + phi / 2 - 2 * phi ^ 2 + phi ^ 3)) * phi_sq

/-! ### Lemma 7.4 -/


/-- For `0 < x < y`, `p(x)/x < p(y)/y` where `p(t) = t⁴ - t² - c t - 1`. -/
theorem quartic_cross (c x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    (x ^ 4 - x ^ 2 - c * x - 1) * y < (y ^ 4 - y ^ 2 - c * y - 1) * x := by
  have hy : 0 < y := lt_trans hx hxy
  have ht : 0 < x * y := mul_pos hx hy
  -- difference = (y - x) * (x*y*(x^2 + x*y + y^2) - x*y + 1)
  have key : 0 < x * y * (x ^ 2 + x * y + y ^ 2) - x * y + 1 := by
    have : x ^ 2 + x * y + y ^ 2 ≥ 3 * (x * y) := by nlinarith [sq_nonneg (x - y)]
    nlinarith [sq_nonneg (x * y - 1 / 6), mul_le_mul_of_nonneg_left this ht.le]
  nlinarith [mul_pos (sub_pos.mpr hxy) key]

theorem lambda_one' (θ : ℝ) (hθ : |θ| ≤ Real.pi / 2) :
    ∃! l : ℝ, 0 < l ∧ l ^ 4 - l ^ 2 - 2 * Real.cos θ * l - 1 = 0 ∧
      (∀ x, l < x → 0 < x ^ 4 - x ^ 2 - 2 * Real.cos θ * x - 1) ∧
      (∀ x, 0 ≤ x → x < l → x ^ 4 - x ^ 2 - 2 * Real.cos θ * x - 1 < 0) ∧
      (θ = 0 → l = phi) := by
  set c := 2 * Real.cos θ with hc
  set p : ℝ → ℝ := fun x => x ^ 4 - x ^ 2 - c * x - 1 with hp
  have c0 : 0 ≤ c := by
    have := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [neg_abs_le θ], by linarith [le_abs_self θ]⟩)
    linarith
  have c2 : c ≤ 2 := by have := Real.cos_le_one θ; linarith
  have cont : Continuous p := by rw [hp]; fun_prop
  -- a root in [0, 2]
  obtain ⟨l, hl, hpl⟩ : ∃ l ∈ Set.Icc (0 : ℝ) 2, p l = 0 := by
    have := intermediate_value_Icc (show (0 : ℝ) ≤ 2 by norm_num) cont.continuousOn
    exact this ⟨by simp [hp], by simp [hp]; nlinarith⟩
  have l0 : 0 < l := by
    rcases eq_or_lt_of_le hl.1 with h | h
    · rw [← h] at hpl; simp [hp] at hpl
    · exact h
  -- sign pattern from the crossing lemma
  have above : ∀ x, l < x → 0 < p x := by
    intro x hx
    have := quartic_cross c l x l0 hx
    have hpl' : l ^ 4 - l ^ 2 - c * l - 1 = 0 := hpl
    rw [hpl', zero_mul] at this
    have : 0 < (x ^ 4 - x ^ 2 - c * x - 1) * l := this
    exact pos_of_mul_pos_left this l0.le
  have below : ∀ x, 0 ≤ x → x < l → p x < 0 := by
    intro x hx0 hx
    rcases eq_or_lt_of_le hx0 with h | h
    · rw [← h]; simp [hp]
    · have := quartic_cross c x l h hx
      have hpl' : l ^ 4 - l ^ 2 - c * l - 1 = 0 := hpl
      rw [hpl', zero_mul] at this
      simp only [hp]
      nlinarith
  refine ⟨l, ⟨l0, hpl, above, below, fun h0 => ?_⟩, ?_⟩
  · -- at θ = 0, φ is a root, so it equals l
    have cv : c = 2 := by rw [hc, h0, Real.cos_zero]; ring
    have hphi : p phi = 0 := by
      simp only [hp, cv]
      have := phi_sq
      linear_combination (phi ^ 2 + phi + 1) * this
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := above phi h; linarith
    · have : 0 ≤ phi := by unfold phi; positivity
      have := below phi this h; linarith
  · rintro l' ⟨l'0, hl', -, -, -⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := below l' l'0.le h; simp only [hp] at this; linarith
    · have := above l' h; simp only [hp] at this; linarith

/-! ### Lemma 7.2 -/

section T4
open Matrix

/-- Weights for `Gᵢ(z)`: the sign at position `i` times `z^{±1}`. -/
noncomputable def φG (i : ℕ) (z : ℂ) (k : ℕ) (b : Bool) : ℂ :=
  (if k = i then (sgn b : ℂ) else 1) * (if b then z else z⁻¹)

theorem zpow_sum' {ι : Type*} (z : ℂ) (hz : z ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    z ^ (∑ j ∈ s, f j) = ∏ j ∈ s, z ^ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hz, ih]

theorem G_eq (m : ℕ) (i : Fin (m + 1)) (z : ℂ) (hz : z ≠ 0) :
    G (m + 1) i z = ∑ ε ∈ adm (m + 1), ∏ k : Fin (m + 1), φG i z k (ε k) := by
  unfold G
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp only [φG, Finset.prod_mul_distrib]
  congr 1
  · have : ∀ k : Fin (m + 1), (if (k : ℕ) = (i : ℕ) then (sgn (ε k) : ℂ) else 1) =
        if k = i then (sgn (ε k) : ℂ) else 1 := fun k => by simp [Fin.val_inj]
    simp only [this, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  · unfold surplus
    rw [zpow_sum' z hz]
    refine Finset.prod_congr rfl fun k _ => ?_
    cases ε k <;> simp [sgn]

/-- The state vector, states ordered `(+,1), (+,2), (-,1), (-,2)`. -/
noncomputable def uS (i : ℕ) (z : ℂ) (m : ℕ) : Fin 4 → ℂ :=
  ![S (φG i z) m true false, S (φG i z) m true true, S (φG i z) m false false,
    S (φG i z) m false true]

theorem uS_zero (i : ℕ) (z : ℂ) :
    uS i z 0 = vecA z ᵥ* (if 0 = i then matE else 1) := by
  by_cases h : 0 = i
  · subst h
    rw [if_pos rfl]
    ext k
    fin_cases k <;> simp [uS, S_zero, φG, vecA, matE, sgn, vecMul, dotProduct,
      Matrix.diagonal]
  · rw [if_neg h]
    ext k
    fin_cases k <;> simp [uS, S_zero, φG, vecA, h, vecMul, dotProduct, Matrix.one_apply]

theorem uS_succ (i : ℕ) (z : ℂ) (m : ℕ) :
    uS i z (m + 1) = uS i z m ᵥ* (matT z * (if m + 1 = i then matE else 1)) := by
  have a := S_succ (φG i z) m true
  have b := S_succ (φG i z) m false
  simp only [Bool.not_true, Bool.not_false] at a b
  by_cases h : m + 1 = i
  · subst h
    rw [if_pos rfl]
    ext k
    fin_cases k <;> simp [uS, a, b, φG, matT, matE, stTrans, stSign, stRun, vecMul, dotProduct,
      Fin.sum_univ_four, Matrix.mul_apply, sgn, Matrix.diagonal] <;> ring
  · rw [if_neg h, Matrix.mul_one]
    ext k
    fin_cases k <;> simp [uS, a, b, φG, h, matT, stTrans, stSign, stRun, vecMul, dotProduct,
      Fin.sum_univ_four] <;> ring

theorem uS_closed (i : ℕ) (z : ℂ) (m : ℕ) :
    uS i z m = vecA z ᵥ* (if m < i then matT z ^ m else matT z ^ i * matE * matT z ^ (m - i)) := by
  induction m with
  | zero =>
    rw [uS_zero]
    by_cases h : 0 = i
    · subst h; simp
    · rw [if_neg h, if_pos (by omega)]; simp
  | succ m ih =>
    rw [uS_succ, ih, vecMul_vecMul]
    congr 1
    by_cases h1 : m + 1 < i
    · rw [if_pos (by omega), if_neg (by omega), if_pos h1, mul_one, pow_succ]
    · by_cases h2 : m + 1 = i
      · rw [if_pos (by omega), if_pos h2, if_neg (by omega), ← h2]
        simp [pow_succ, Matrix.mul_assoc]
      · rw [if_neg (by omega), if_neg h2, if_neg h1, mul_one,
          show m + 1 - i = (m - i) + 1 by omega, pow_succ]
        simp [Matrix.mul_assoc]

theorem matT_eq (z : ℂ) : matT z = !![0, z, z⁻¹, 0; 0, 0, z⁻¹, 0; z, 0, 0, z⁻¹; z, 0, 0, 0] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [matT, stTrans, stSign, stRun]

theorem charpoly_T (z : ℂ) (hz : z ≠ 0) (x : ℂ) :
    (x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - matT z).det = x ^ 4 - x ^ 2 - (z + z⁻¹) * x - 1 := by
  rw [matT_eq]
  have e : x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - !![0, z, z⁻¹, 0; 0, 0, z⁻¹, 0; z, 0, 0, z⁻¹; z, 0, 0, 0] =
      !![x, -z, -z⁻¹, 0; 0, x, -z⁻¹, 0; -z, 0, x, -z⁻¹; -z, 0, 0, x] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [e, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three]
  simp only [show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 by decide,
    show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 by decide]
  simp
  field_simp
  ring

theorem transfer_4x4' (n : ℕ) (i : Fin n) (z : ℂ) (hz : z ≠ 0) :
    G n i z = vecA z ⬝ᵥ ((matT z ^ i.val * matE * matT z ^ (n - 1 - i.val)) *ᵥ fun _ => 1) ∧
    ∀ x : ℂ, (x • (1 : Matrix (Fin 4) (Fin 4) ℂ) - matT z).det =
      x ^ 4 - x ^ 2 - (z + z⁻¹) * x - 1 := by
  refine ⟨?_, charpoly_T z hz⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [G_eq m i z hz, sum_adm_eq_S, dotProduct_mulVec]
  have hc := uS_closed i z m
  rw [if_neg (by have := i.isLt; omega), show m + 1 - 1 - (i : ℕ) = m - i by omega] at *
  rw [← hc]
  simp [uS, dotProduct, Fin.sum_univ_four]

end T4

/-! ### Lemma 7.5 -/


theorem int_cos_even (j : ℤ) :
    ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos ((2 * (j : ℝ)) * θ) =
      if j = 0 then Real.pi else 0 := by
  split_ifs with hj
  · subst hj; simp
  · have hc : (2 * (j : ℝ)) ≠ 0 := by
      have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hc, integral_cos]
    have e1 : 2 * (j : ℝ) * (Real.pi / 2) = (j : ℝ) * Real.pi := by ring
    have e2 : 2 * (j : ℝ) * (-(Real.pi / 2)) = ((-j : ℤ) : ℝ) * Real.pi := by push_cast; ring
    rw [e1, e2, Real.sin_int_mul_pi, Real.sin_int_mul_pi]; simp

theorem re_term (ι : ℕ) (θ : ℝ) (c : ℤ) (k : ℤ) :
    (Complex.exp (-((ι : ℂ) * θ * Complex.I)) * ((c : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I))).re =
      (c : ℝ) * Real.cos (((k : ℝ) - ι) * θ) := by
  have : Complex.exp (-((ι : ℂ) * θ * Complex.I)) * ((c : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)) =
      ((c : ℝ) : ℂ) * Complex.exp ((((k : ℝ) - ι) * θ : ℝ) * Complex.I) := by
    rw [← mul_assoc, mul_comm _ (c : ℂ), mul_assoc, ← Complex.exp_add]
    push_cast; ring_nf
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem integral_rep' (n : ℕ) (i : Fin n) (h : ℤ → ℤ) (hh : IsH n i h) :
    (D n i : ℝ) = (1 / Real.pi) * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
      (Complex.exp (-(((if n % 2 = 0 then 1 else 0 : ℕ) : ℂ) * θ * Complex.I)) *
        ∑ k ∈ Icc (-(n : ℤ)) n, (h k : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)).re := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  set ι : ℕ := if n % 2 = 0 then 1 else 0 with hι
  have hD : D n i = h ι := by
    rw [(D_via_H' n i h hh).2.1, hι]; split_ifs <;> simp
  have pt : ∀ θ : ℝ, (Complex.exp (-((ι : ℂ) * θ * Complex.I)) *
        ∑ k ∈ Icc (-(n : ℤ)) n, (h k : ℂ) * Complex.exp ((k : ℂ) * θ * Complex.I)).re =
      ∑ k ∈ Icc (-(n : ℤ)) n, (h k : ℝ) * Real.cos (((k : ℝ) - ι) * θ) := by
    intro θ
    rw [Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ => re_term ι θ (h k) k
  simp only [pt]
  rw [intervalIntegral.integral_finsetSum (fun k _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  have term : ∀ k : ℤ, ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), (h k : ℝ) * Real.cos (((k : ℝ) - ι) * θ) =
      (h k : ℝ) * if k = ι then Real.pi else 0 := by
    intro k
    rw [intervalIntegral.integral_const_mul]
    by_cases hk : h k = 0
    · simp [hk]
    · have hp := (H_exists' n i).2 h hh k hk
      have e : (k : ℤ) - (ι : ℤ) = 2 * ((k - ι) / 2) := by rw [hι]; split_ifs <;> push_cast <;> omega
      have e' : ((k : ℝ) - ι) = 2 * (((k - ι) / 2 : ℤ) : ℝ) := by exact_mod_cast e
      rw [e', int_cos_even]
      congr 1
      have : ((k - ι) / 2 = 0) ↔ k = ι := by omega
      simp only [this]
  rw [Finset.sum_congr rfl fun k _ => term k]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq' (Icc (-(n : ℤ)) n) (ι : ℤ) (fun k => (h k : ℝ) * Real.pi)]
  rw [if_pos (by simp only [Finset.mem_Icc]; rw [hι]; split_ifs <;> push_cast <;> omega), hD]
  field_simp

section L711
open Real


theorem phi_eq : phi = goldenRatio := rfl

theorem binet (k : ℕ) : ((F k : ℤ) : ℝ) = (goldenRatio ^ k - goldenConj ^ k) / √5 := by
  simp only [F, Int.cast_natCast]; exact coe_fib_eq k

theorem conj_pow_abs (k : ℕ) : |goldenConj ^ k| ≤ 1 := by
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith [neg_one_lt_goldenConj, goldenConj_neg]

theorem gold_pow_ge_one (k : ℕ) : 1 ≤ goldenRatio ^ k := one_le_pow₀ one_lt_goldenRatio.le

theorem sqrt5_eq : √5 = goldenRatio - goldenConj := goldenRatio_sub_goldenConj.symm

theorem sqrt5_gt : (2 : ℝ) < √5 := by
  rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Piece (a): `2 F_L F_M - (2/5)(φ^{L+M} - ψ^L φ^M) = (2/5)(ψ^{L+M} - φ^L ψ^M)`. -/
theorem piece_a (L M : ℕ) :
    2 * ((F L : ℤ) : ℝ) * ((F M : ℤ) : ℝ) -
      2 / 5 * (goldenRatio ^ (L + M) - goldenConj ^ L * goldenRatio ^ M) =
      2 / 5 * (goldenConj ^ (L + M) - goldenRatio ^ L * goldenConj ^ M) := by
  rw [binet, binet, pow_add, pow_add]
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination (-(goldenRatio ^ L - goldenConj ^ L) * (goldenRatio ^ M - goldenConj ^ M)) * h5

theorem lucas_binet (x : ℕ) :
    (Nat.fib x : ℝ) + (Nat.fib (x + 2) : ℝ) = goldenRatio ^ (x + 1) + goldenConj ^ (x + 1) := by
  rw [coe_fib_eq, coe_fib_eq, sqrt5_eq]
  have hne : goldenRatio - goldenConj ≠ 0 := by rw [← sqrt5_eq]; positivity
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  field_simp
  linear_combination (goldenRatio ^ x - goldenConj ^ x) * goldenRatio_mul_goldenConj +
    (goldenConj ^ x - goldenRatio ^ x) / 4 * h5

theorem piece_b (L M : ℕ) : |((gN L M : ℤ) : ℝ) - gam L * goldenRatio ^ M| ≤ 1 := by
  have q1 := neg_one_lt_goldenConj
  have q0 := goldenConj_neg
  have s2 := sqrt5_gt
  have hq := conj_pow_abs M
  unfold gN gam
  rw [← phi_eq]
  split_ifs with h0 h1
  · push_cast
    rw [lucas_binet, phi_eq, pow_succ]
    have : |goldenConj ^ (M + 1)| ≤ 1 := conj_pow_abs _
    rw [pow_succ] at this
    convert this using 2; ring
  · push_cast
    rw [coe_fib_eq, coe_fib_eq, phi_eq]
    have e : (goldenRatio ^ (M + 1) - goldenConj ^ (M + 1)) / √5 - (goldenRatio ^ M - goldenConj ^ M) / √5 -
        1 / (√5 * goldenRatio) * goldenRatio ^ M = -(goldenConj ^ M * (goldenConj - 1)) / √5 := by
      have hne : goldenRatio ≠ 0 := goldenRatio_ne_zero
      have hs : √5 ≠ 0 := by positivity
      have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      field_simp
      linear_combination (√5 * goldenRatio ^ M) * goldenRatio_sq + goldenRatio ^ M * (1 - √5 / 4) * h5
    rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √5)]
    rw [div_le_one (by positivity)]
    have : |goldenConj - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (goldenConj ^ M), abs_nonneg (goldenConj - 1)]
  · push_cast
    rw [coe_fib_eq, phi_eq]
    have e : -((goldenRatio ^ (M + 3) - goldenConj ^ (M + 3)) / √5) -
        -goldenRatio ^ 3 / √5 * goldenRatio ^ M = goldenConj ^ (M + 3) / √5 := by ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √5), div_le_one (by positivity)]
    linarith [conj_pow_abs (M + 3)]

theorem piece_c (M L : ℕ) : |((gN M L : ℤ) : ℝ)| ≤ 3 * goldenRatio ^ L := by
  have q1 := neg_one_lt_goldenConj
  have q0 := goldenConj_neg
  have s2 := sqrt5_gt
  have p2 := goldenRatio_lt_two
  have p1 := one_lt_goldenRatio
  have g1 := gold_pow_ge_one L
  unfold gN
  split_ifs with h0 h1
  · push_cast
    rw [lucas_binet, pow_succ, pow_succ]
    have := conj_pow_abs L
    rw [abs_le] at this ⊢
    constructor <;> nlinarith
  · push_cast
    rw [coe_fib_eq, coe_fib_eq]
    have e : (goldenRatio ^ (L + 1) - goldenConj ^ (L + 1)) / √5 - (goldenRatio ^ L - goldenConj ^ L) / √5 =
        (goldenRatio ^ L * (goldenRatio - 1) - goldenConj ^ L * (goldenConj - 1)) / √5 := by ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √5), div_le_iff₀ (by positivity)]
    have a1 : |goldenRatio ^ L * (goldenRatio - 1)| ≤ goldenRatio ^ L := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]; nlinarith
    have a2 : |goldenConj ^ L * (goldenConj - 1)| ≤ 2 := by
      rw [abs_mul]
      have : |goldenConj - 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
      nlinarith [conj_pow_abs L, abs_nonneg (goldenConj ^ L), abs_nonneg (goldenConj - 1)]
    calc _ ≤ |goldenRatio ^ L * (goldenRatio - 1)| + |goldenConj ^ L * (goldenConj - 1)| := abs_sub _ _
      _ ≤ goldenRatio ^ L + 2 := by linarith
      _ ≤ 3 * goldenRatio ^ L * √5 := by nlinarith
  · push_cast
    rw [coe_fib_eq, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √5), div_le_iff₀ (by positivity)]
    have p3 : goldenRatio ^ 3 ≤ 5 := by nlinarith [goldenRatio_sq]
    calc _ ≤ |goldenRatio ^ (L + 3)| + |goldenConj ^ (L + 3)| := abs_sub _ _
      _ ≤ 5 * goldenRatio ^ L + 1 := by
        rw [abs_of_pos (by positivity), pow_add]
        nlinarith [conj_pow_abs (L + 3)]
      _ ≤ 3 * goldenRatio ^ L * √5 := by nlinarith

theorem two_phi_A (L M : ℕ) :
    2 * phi ^ (L + M) * Acoef L =
      2 / 5 * (goldenRatio ^ (L + M) - goldenConj ^ L * goldenRatio ^ M) + gam L * goldenRatio ^ M := by
  unfold Acoef
  rw [phi_eq, inv_goldenRatio]
  have hp : goldenRatio ^ L ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
  have key : (-1 : ℝ) ^ L * (-goldenConj) ^ (2 * L) * goldenRatio ^ L = goldenConj ^ L := by
    rw [pow_mul, neg_sq]
    have k1 : (goldenConj ^ 2) ^ L * goldenRatio ^ L = goldenConj ^ L * (-1) ^ L := by
      rw [← mul_pow, ← mul_pow]; congr 1; linear_combination goldenConj * goldenConj_mul_goldenRatio
    calc (-1 : ℝ) ^ L * (goldenConj ^ 2) ^ L * goldenRatio ^ L
        = (-1) ^ L * ((goldenConj ^ 2) ^ L * goldenRatio ^ L) := by ring
      _ = ((-1) * (-1)) ^ L * goldenConj ^ L := by rw [k1, mul_pow]; ring
      _ = goldenConj ^ L := by norm_num
  rw [pow_add]
  field_simp
  linear_combination (-2 : ℝ) * key

theorem W_split (L M : ℕ) :
    ((W (L + M + 1) ⟨L, by omega⟩ : ℤ) : ℝ) =
      2 * ((F L : ℤ) : ℝ) * ((F M : ℤ) : ℝ) + ((gN M L : ℤ) : ℝ) + ((gN L M : ℤ) : ℝ) := by
  rw [W_formula_nat]
  have : L + M + 1 - 1 - L = M := by omega
  simp only [this]
  push_cast; ring

theorem bound_X (L M : ℕ) :
    |((W (L + M + 1) ⟨L, by omega⟩ : ℤ) : ℝ) - 2 * phi ^ (L + M) * Acoef L| ≤
      24 / 5 * goldenRatio ^ L := by
  rw [W_split, two_phi_A]
  have ha := piece_a L M
  have hb := piece_b L M
  have hc := piece_c M L
  have e : 2 * ((F L : ℤ) : ℝ) * ((F M : ℤ) : ℝ) + ((gN M L : ℤ) : ℝ) + ((gN L M : ℤ) : ℝ) -
      (2 / 5 * (goldenRatio ^ (L + M) - goldenConj ^ L * goldenRatio ^ M) + gam L * goldenRatio ^ M) =
      2 / 5 * (goldenConj ^ (L + M) - goldenRatio ^ L * goldenConj ^ M) +
        (((gN L M : ℤ) : ℝ) - gam L * goldenRatio ^ M) + ((gN M L : ℤ) : ℝ) := by
    rw [← ha]; ring
  rw [e]
  have h1 : |2 / 5 * (goldenConj ^ (L + M) - goldenRatio ^ L * goldenConj ^ M)| ≤ 4 / 5 * goldenRatio ^ L := by
    have c1 := conj_pow_abs (L + M)
    have c2 := conj_pow_abs M
    have g1 := gold_pow_ge_one L
    have hp : 0 < goldenRatio ^ L := by positivity
    rw [abs_le] at c1 c2 ⊢
    constructor <;> nlinarith
  have hg := gold_pow_ge_one L
  calc _ ≤ |2 / 5 * (goldenConj ^ (L + M) - goldenRatio ^ L * goldenConj ^ M)| +
        |((gN L M : ℤ) : ℝ) - gam L * goldenRatio ^ M| + |((gN M L : ℤ) : ℝ)| := abs_add_three _ _ _
    _ ≤ _ := by linarith

theorem lemma_7_11' :
    (∀ L M : ℕ, 1 ≤ M →
      |(W (L + M + 1) ⟨L, by omega⟩ : ℝ) / (2 * phi ^ (L + M)) - Acoef L| ≤ 3 * phi⁻¹ ^ M) ∧
    ∀ L L₁ : ℕ, L₁ ≤ L →
      1 / 5 - phi⁻¹ ^ (2 * L₁) / 5 - phi ^ 3 / (2 * Real.sqrt 5) * phi⁻¹ ^ L₁ ≤ Acoef L := by
  constructor
  · intro L M _
    have hX := bound_X L M
    have hpos : 0 < 2 * phi ^ (L + M) := by rw [phi_eq]; positivity
    have e : (W (L + M + 1) ⟨L, by omega⟩ : ℝ) / (2 * phi ^ (L + M)) - Acoef L =
        (((W (L + M + 1) ⟨L, by omega⟩ : ℤ) : ℝ) - 2 * phi ^ (L + M) * Acoef L) / (2 * phi ^ (L + M)) := by
      rw [eq_div_iff hpos.ne', sub_mul, div_mul_cancel₀ _ hpos.ne']; ring
    rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hm : phi⁻¹ ^ M * phi ^ (L + M) = phi ^ L := by
      rw [pow_add, inv_pow]; field_simp [phi_eq, goldenRatio_ne_zero]
    rw [phi_eq] at hm hX ⊢
    have hg : 0 ≤ goldenRatio ^ L := by positivity
    have h6 : 3 * goldenRatio⁻¹ ^ M * (2 * goldenRatio ^ (L + M)) = 6 * goldenRatio ^ L := by
      rw [← hm]; ring
    rw [h6]; linarith
  · intro L L₁ hL
    unfold Acoef
    have hp : 0 < phi := by rw [phi_eq]; exact goldenRatio_pos
    have hp1 : 1 ≤ phi := by rw [phi_eq]; exact one_lt_goldenRatio.le
    have hi0 : 0 < phi⁻¹ := inv_pos.mpr hp
    have hi1 : phi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1
    have hs : 0 < √5 := by positivity
    have hgam : -phi ^ 3 / √5 ≤ gam L := by
      unfold gam
      have : 0 < phi ^ 3 / √5 := by positivity
      split_ifs
      · have : 0 ≤ phi := hp.le; rw [neg_div]; linarith
      · have : 0 < 1 / (√5 * phi) := by positivity
        rw [neg_div]; linarith
      · exact le_rfl
    have hpow1 : (-1 : ℝ) ^ L * phi⁻¹ ^ (2 * L) ≤ phi⁻¹ ^ (2 * L₁) := by
      have a : (-1 : ℝ) ^ L * phi⁻¹ ^ (2 * L) ≤ phi⁻¹ ^ (2 * L) := by
        rcases neg_one_pow_eq_or ℝ L with h | h <;> rw [h]
        · simp
        · have : 0 ≤ phi⁻¹ ^ (2 * L) := by positivity
          linarith
      exact a.trans (pow_le_pow_of_le_one hi0.le hi1 (by omega))
    have hpow2 : phi⁻¹ ^ L ≤ phi⁻¹ ^ L₁ := pow_le_pow_of_le_one hi0.le hi1 hL
    have hq : gam L / (2 * phi ^ L) = gam L / 2 * phi⁻¹ ^ L := by
      rw [inv_pow]; field_simp
    rw [hq]
    have hc : 0 ≤ phi ^ 3 / (2 * √5) := by positivity
    have h3 : gam L / 2 ≥ -(phi ^ 3 / (2 * √5)) := by
      have : -phi ^ 3 / √5 / 2 = -(phi ^ 3 / (2 * √5)) := by field_simp
      linarith
    have hi : 0 ≤ phi⁻¹ ^ L := by positivity
    nlinarith


end L711

section L73


open Complex

theorem disc_iff (s : ℂ) :
    (∃ x : ℂ, x ^ 4 - x ^ 2 - s * x - 1 = 0 ∧ 4 * x ^ 3 - 2 * x - s = 0) ↔
      -27 * s ^ 4 + 148 * s ^ 2 - 400 = 0 := by
  constructor
  · rintro ⟨x, h1, h2⟩
    linear_combination (16 * (9 * s ^ 2 * x ^ 2 - 6 * s ^ 2 - 11 * s * x - 10 * x ^ 2 + 25)) * h1 +
      (27 * s ^ 3 - 36 * s ^ 2 * x ^ 3 + 42 * s ^ 2 * x + 44 * s * x ^ 2 - 52 * s + 40 * x ^ 3 - 120 * x) * h2
  · intro hD
    have hne : 9 * s ^ 2 - 10 ≠ 0 := by
      intro h
      have : (2420 / 9 : ℂ) = 0 := by
        linear_combination (-3 * s ^ 2 + 118 / 9) * h - hD
      norm_num at this
    have hp4 : (9 * s ^ 2 - 10) ^ 4 ≠ 0 := pow_ne_zero _ hne
    have hp3 : (9 * s ^ 2 - 10) ^ 3 ≠ 0 := pow_ne_zero _ hne
    set t := 9 * s ^ 2 - 10 with ht
    refine ⟨-11 * s / t, ?_, ?_⟩
    · have hy : -11 * s / t * t = -11 * s := div_mul_cancel₀ _ hne
      have key : ((-11 * s / t) ^ 4 - (-11 * s / t) ^ 2 - s * (-11 * s / t) - 1) * t ^ 4 =
          (-54 * s ^ 4 - 23 * s ^ 2 + 25) * (-27 * s ^ 4 + 148 * s ^ 2 - 400) := by
        have e : ((-11 * s / t) ^ 4 - (-11 * s / t) ^ 2 - s * (-11 * s / t) - 1) * t ^ 4 =
            (-11 * s / t * t) ^ 4 - (-11 * s / t * t) ^ 2 * t ^ 2 - s * (-11 * s / t * t) * t ^ 3 - t ^ 4 := by
          ring
        rw [e, hy, ht]; ring
      rw [hD, mul_zero] at key
      exact (mul_eq_zero.mp key).resolve_right hp4
    · have hy : -11 * s / t * t = -11 * s := div_mul_cancel₀ _ hne
      have key : (4 * (-11 * s / t) ^ 3 - 2 * (-11 * s / t) - s) * t ^ 3 =
          (27 * s ^ 3 - 8 * s) * (-27 * s ^ 4 + 148 * s ^ 2 - 400) := by
        have e : (4 * (-11 * s / t) ^ 3 - 2 * (-11 * s / t) - s) * t ^ 3 =
            4 * (-11 * s / t * t) ^ 3 - 2 * (-11 * s / t * t) * t ^ 2 - s * t ^ 3 := by ring
        rw [e, hy, ht]; ring
      rw [hD, mul_zero] at key
      exact (mul_eq_zero.mp key).resolve_right hp3

theorem exp_1128 : Real.exp 1.128 ≤ 3.0895 := by
  have h1 := Real.exp_one_lt_d9
  have hb := Real.exp_bound (x := 0.128) (by rw [abs_of_pos (by norm_num)]; norm_num) (n := 5) (by norm_num)
  rw [abs_le] at hb
  have h2 : Real.exp 0.128 ≤ 1.13656 := by
    have := hb.2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_of_pos (by norm_num : (0 : ℝ) < 0.128)] at this
    norm_num at this
    linarith
  have e : Real.exp 1.128 = Real.exp 1 * Real.exp 0.128 := by rw [← Real.exp_add]; norm_num
  rw [e]
  have : 0 < Real.exp 0.128 := Real.exp_pos _
  nlinarith

theorem cosh_1128 : Real.cosh 1.128 ≤ 1.707 := by
  rw [Real.cosh_eq]
  have hE := exp_1128
  have h1 : 1 ≤ Real.exp 1.128 := Real.one_le_exp (by norm_num)
  have hinv : Real.exp (-1.128) = (Real.exp 1.128)⁻¹ := Real.exp_neg _
  rw [hinv]
  set E := Real.exp 1.128
  have hE0 : 0 < E := by positivity
  have : E + E⁻¹ ≤ 3.414 := by
    have hk : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hE), inv_pos.mpr hE0]
  linarith

theorem disc_cos_ne (w : ℂ) (hw : |w.im| < 0.564) :
    -27 * (2 * Complex.cos w) ^ 4 + 148 * (2 * Complex.cos w) ^ 2 - 400 ≠ 0 := by
  intro hD
  set a : ℝ := 2 * w.re
  set b : ℝ := 2 * w.im
  have hw2 : 2 * w = (a : ℂ) + (b : ℂ) * I := by
    conv_lhs => rw [← re_add_im w]
    simp only [a, b]; push_cast; ring
  set x : ℝ := Real.cos a * Real.cosh b
  set y : ℝ := -(Real.sin a * Real.sinh b)
  have hc2 : Complex.cos (2 * w) = (x : ℂ) + (y : ℂ) * I := by
    rw [hw2, cos_add_mul_I]
    simp only [x, y]; push_cast; ring
  have hq : 27 * Complex.cos (2 * w) ^ 2 - 20 * Complex.cos (2 * w) + 53 = 0 := by
    rw [Complex.cos_two_mul]
    linear_combination (-1 / 4 : ℂ) * hD
  rw [hc2] at hq
  have hre := congrArg Complex.re hq
  have him := congrArg Complex.im hq
  simp [pow_two] at hre him
  have hy : y ≠ 0 := by
    intro h0; rw [h0] at hre; nlinarith [sq_nonneg (27 * x - 10)]
  have hx : x = 10 / 27 := by
    have : y * (54 * x - 20) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hy
    · linarith
  have hy2 : y ^ 2 = 1331 / 729 := by rw [hx] at hre; nlinarith
  have ident : x ^ 2 * Real.sinh b ^ 2 + y ^ 2 * Real.cosh b ^ 2 = Real.cosh b ^ 2 * Real.sinh b ^ 2 := by
    simp only [x, y]
    linear_combination (Real.cosh b ^ 2 * Real.sinh b ^ 2) * (Real.sin_sq_add_cos_sq a)
  rw [hx, hy2, Real.cosh_sq'] at ident
  set u := Real.sinh b ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hcb : Real.cosh b ≤ 1.707 := by
    refine le_trans (Real.cosh_le_cosh.mpr ?_) cosh_1128
    simp only [b]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 1.128)]
    linarith
  have hcb1 : 1 ≤ Real.cosh b := Real.one_le_cosh b
  have hu1 : u ≤ 1.914 := by
    have : Real.cosh b ^ 2 = 1 + u := Real.cosh_sq' b
    nlinarith
  nlinarith [mul_nonneg hu0 (sub_nonneg.mpr hu1)]

theorem simple_roots' :
    (∀ s : ℂ, (∃ x : ℂ, x ^ 4 - x ^ 2 - s * x - 1 = 0 ∧ 4 * x ^ 3 - 2 * x - s = 0) ↔
      -27 * s ^ 4 + 148 * s ^ 2 - 400 = 0) ∧
    ∀ w : ℂ, |w.im| < 0.564 → -27 * (2 * Complex.cos w) ^ 4 + 148 * (2 * Complex.cos w) ^ 2 - 400 ≠ 0 :=
  ⟨disc_iff, disc_cos_ne⟩


end L73

end Miyadera2026.Lib

namespace Miyadera2026.Items
open Finset Matrix

theorem simple_roots :
    (∀ s : ℂ, (∃ x : ℂ, x ^ 4 - x ^ 2 - s * x - 1 = 0 ∧ 4 * x ^ 3 - 2 * x - s = 0) ↔
      -27 * s ^ 4 + 148 * s ^ 2 - 400 = 0) ∧
    ∀ w : ℂ, |w.im| < 0.564 → -27 * (2 * Complex.cos w) ^ 4 + 148 * (2 * Complex.cos w) ^ 2 - 400 ≠ 0 :=
  Lib.simple_roots'

end Miyadera2026.Items

open Finset Matrix Miyadera2026

theorem solution :
    (∀ s : ℂ, (∃ x : ℂ, x ^ 4 - x ^ 2 - s * x - 1 = 0 ∧ 4 * x ^ 3 - 2 * x - s = 0) ↔
      -27 * s ^ 4 + 148 * s ^ 2 - 400 = 0) ∧
    ∀ w : ℂ, |w.im| < 0.564 → -27 * (2 * Complex.cos w) ^ 4 + 148 * (2 * Complex.cos w) ^ 2 - 400 ≠ 0 :=
  Items.simple_roots
