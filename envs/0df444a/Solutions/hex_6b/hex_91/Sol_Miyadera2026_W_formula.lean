-- Prove2me | solution 1 for Miyadera2026.W_formula
-- status  : ACCEPTED   (prove)
-- author  : @frknbls
-- created : 2026-12-02T16:59:14.709191+00:00
-- url     : https://prove2.me/submissions/63008932-855a-4fd3-ad74-fdf0429cbabb

import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs

namespace Miyadera2026
open Finset Matrix

namespace WAux

def stepM (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ := if b then matA else matB

def prodM (s : ℕ → Bool) : ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => 1
  | k + 1 => stepM (s k) * prodM s k

def wt (s : ℕ → Bool) {n : ℕ} (ε : Fin (n + 1) → Bool) : ℤ :=
  ∏ j : Fin n, if s j.val then sgn (ε j.castSucc) * sgn (ε j.succ) else 1

def lastSt {n : ℕ} (ε : Fin (n + 1) → Bool) : Fin 2 :=
  if h : 0 < n then (if ε (Fin.last n) = ε ⟨n - 1, by omega⟩ then 1 else 0) else 0

def U (s : ℕ → Bool) {n : ℕ} (ε : Fin (n + 1) → Bool) (st : Fin 2) : ℤ :=
  if IsAdmissible ε ∧ lastSt ε = st then wt s ε else 0

def V (s : ℕ → Bool) (n : ℕ) : Fin 2 → ℤ := fun st => ∑ ε : Fin (n + 1) → Bool, U s ε st

lemma snocF {n : ℕ} (ε : Fin (n + 1) → Bool) (b : Bool) (k : ℕ) (hk : k < n + 2) :
    (Fin.snoc ε b : Fin (n + 2) → Bool) ⟨k, hk⟩ = if h : k < n + 1 then ε ⟨k, h⟩ else b := by
  simp only [Fin.snoc]
  split_ifs <;> rfl

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  cases b <;> simp [sgn]

lemma adm_snoc {n : ℕ} (ε : Fin (n + 1) → Bool) (b : Bool) :
    IsAdmissible (Fin.snoc ε b : Fin (n + 2) → Bool) ↔
      IsAdmissible ε ∧ ¬ (lastSt ε = 1 ∧ b = ε (Fin.last n)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j hj
      have := h ⟨j.val, by omega⟩ (by simp only [Fin.val_mk]; omega)
      simp only [snocF] at this
      rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)] at this
      simpa using this
    · rintro ⟨hl, hb⟩
      unfold lastSt at hl
      split_ifs at hl with h0 h1
      · have := h ⟨n - 1, by omega⟩ (by simp only [Fin.val_mk]; omega)
        simp only [snocF] at this
        rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by omega)] at this
        apply this
        have e : (⟨n - 1 + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp; omega
        rw [e]
        exact ⟨h1.symm, hb.symm⟩
      · exact absurd hl (by decide)
      · exact absurd hl (by decide)
  · rintro ⟨h1, h2⟩ ⟨j, hj0⟩ hj
    simp only [Fin.val_mk] at hj
    by_cases hlt : j + 2 < n + 1
    · have := h1 ⟨j, by omega⟩ hlt
      simp only [snocF]
      rw [dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
      simpa using this
    · simp only [snocF]
      rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by omega)]
      rintro ⟨ha, hb⟩
      apply h2
      have hn : 0 < n := by omega
      have e1 : (⟨j + 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by
        ext; simp; omega
      have e2 : (⟨j, by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ := by
        ext; simp; omega
      rw [e1] at ha hb
      rw [e2] at ha
      refine ⟨?_, hb.symm⟩
      unfold lastSt
      rw [dif_pos hn, if_pos ha.symm]

lemma lastSt_snoc {n : ℕ} (ε : Fin (n + 1) → Bool) (b : Bool) :
    lastSt (Fin.snoc ε b : Fin (n + 2) → Bool) = if b = ε (Fin.last n) then 1 else 0 := by
  unfold lastSt
  rw [dif_pos (by omega)]
  have : (Fin.last (n + 1)) = ⟨n + 1, by omega⟩ := rfl
  rw [this, snocF, snocF, dif_neg (by omega), dif_pos (by omega)]
  have e : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := by ext; simp
  rw [e]

lemma wt_snoc (s : ℕ → Bool) {n : ℕ} (ε : Fin (n + 1) → Bool) (b : Bool) :
    wt s (Fin.snoc ε b : Fin (n + 2) → Bool) =
      wt s ε * (if s n then sgn (ε (Fin.last n)) * sgn b else 1) := by
  unfold wt
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    have hj : j.castSucc.succ = j.succ.castSucc := by ext; simp
    simp only [Fin.val_castSucc, Fin.snoc_castSucc, hj]
  · simp

lemma step_one (s : ℕ → Bool) {n : ℕ} (ε : Fin (n + 1) → Bool) (st : Fin 2) :
    ∑ b : Bool, U s (Fin.snoc ε b : Fin (n + 2) → Bool) st =
      stepM (s n) st 0 * U s ε 0 + stepM (s n) st 1 * U s ε 1 := by
  simp only [U, adm_snoc, lastSt_snoc, wt_snoc, Fintype.sum_bool]
  by_cases ha : IsAdmissible ε
  · generalize lastSt ε = t
    generalize s n = c
    generalize ε (Fin.last n) = d
    generalize wt s ε = w
    fin_cases t <;> fin_cases st <;> cases c <;> cases d <;>
      simp [stepM, matA, matB, sgn, ha]
  · simp [ha]

lemma V_succ (s : ℕ → Bool) (n : ℕ) : V s (n + 1) = stepM (s n) *ᵥ V s n := by
  funext st
  have h1 : V s (n + 1) st =
      ∑ ε : Fin (n + 1) → Bool, ∑ b : Bool, U s (Fin.snoc ε b : Fin (n + 2) → Bool) st := by
    unfold V
    rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [h1]
  simp_rw [step_one]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp [mulVec, dotProduct, Fin.sum_univ_two, V]

lemma V_zero (s : ℕ → Bool) : V s 0 = ![2, 0] := by
  funext st
  unfold V U
  have hA : ∀ ε : Fin 1 → Bool, IsAdmissible ε := by
    intro ε j hj
    omega
  have hL : ∀ ε : Fin 1 → Bool, lastSt ε = 0 := by
    intro ε
    simp [lastSt]
  have hW : ∀ ε : Fin 1 → Bool, wt s ε = 1 := by
    intro ε
    simp [wt]
  simp only [hA, hL, hW, true_and]
  fin_cases st <;> simp

lemma V_eq (s : ℕ → Bool) (n : ℕ) : V s n = prodM s n *ᵥ ![2, 0] := by
  induction n with
  | zero => simp [V_zero, prodM]
  | succ k ih => rw [V_succ, ih, prodM, mulVec_mulVec]

lemma prodM_eq (s : ℕ → Bool) (i p : ℕ) (hip : i ≤ p)
    (hs : ∀ j, s j = true ↔ (i ≤ j ∧ j < p)) (k : ℕ) :
    prodM s k = matB ^ (k - p) * matA ^ (min k p - i) * matB ^ (min k i) := by
  induction k with
  | zero => simp [prodM]
  | succ k ih =>
    rw [prodM, ih]
    by_cases h1 : k < i
    · have hf : s k = false := by
        rw [Bool.eq_false_iff]; intro h; have := (hs k).1 h; omega
      rw [hf, show k - p = 0 by omega, show min k p - i = 0 by omega, show min k i = k by omega,
        show k + 1 - p = 0 by omega, show min (k + 1) p - i = 0 by omega,
        show min (k + 1) i = k + 1 by omega]
      simp [stepM, pow_succ']
    · by_cases h2 : k < p
      · have ht : s k = true := (hs k).2 ⟨by omega, h2⟩
        rw [ht, show k - p = 0 by omega, show min k p - i = k - i by omega,
          show min k i = i by omega, show k + 1 - p = 0 by omega,
          show min (k + 1) p - i = k - i + 1 by omega, show min (k + 1) i = i by omega]
        simp [stepM, pow_succ', mul_assoc]
      · have hf : s k = false := by
          rw [Bool.eq_false_iff]; intro h; have := (hs k).1 h; omega
        rw [hf, show min k p - i = p - i by omega, show min k i = i by omega,
          show k + 1 - p = k - p + 1 by omega, show min (k + 1) p - i = p - i by omega,
          show min (k + 1) i = i by omega]
        simp [stepM, pow_succ', mul_assoc]

lemma tele {m : ℕ} (ε : Fin (m + 1) → Bool) (i p : Fin (m + 1)) (hip : i ≤ p) :
    wt (fun j => decide (i.val ≤ j ∧ j < p.val)) ε = sgn (ε i) * sgn (ε p) := by
  set e : ℕ → ℤ := fun k => if h : k < m + 1 then sgn (ε ⟨k, h⟩) else 1 with he
  have hsq : ∀ k, e k * e k = 1 := by
    intro k
    simp only [he]
    split_ifs
    · exact sgn_mul_self _
    · simp
  have h1 : wt (fun j => decide (i.val ≤ j ∧ j < p.val)) ε =
      ∏ j ∈ range m, (if (i.val ≤ j ∧ j < p.val) then e j * e (j + 1) else 1) := by
    unfold wt
    rw [← Fin.prod_univ_eq_prod_range]
    apply Finset.prod_congr rfl
    intro j _
    have a1 : j.val < m + 1 := by omega
    have a2 : j.val + 1 < m + 1 := by omega
    simp only [he, dif_pos a1, dif_pos a2, decide_eq_true_eq]
    rfl
  have h2 : ∏ j ∈ range m, (if (i.val ≤ j ∧ j < p.val) then e j * e (j + 1) else 1) =
      ∏ j ∈ Ico i.val p.val, e j * e (j + 1) := by
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    have := p.isLt
    omega
  have h3 : ∀ q, i.val ≤ q → ∏ j ∈ Ico i.val q, e j * e (j + 1) = e i.val * e q := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp [hsq]
    | succ q hq ih =>
      rw [Finset.prod_Ico_succ_top hq, ih]
      calc e i.val * e q * (e q * e (q + 1)) = e i.val * (e q * e q) * e (q + 1) := by ring
        _ = e i.val * e (q + 1) := by rw [hsq]; ring
  rw [h1, h2, h3 p.val hip]
  have hp : (p : ℕ) < m + 1 := p.isLt
  have hi : (i : ℕ) < m + 1 := i.isLt
  simp only [he, dif_pos hp, dif_pos hi, Fin.eta]

end WAux

open WAux in
theorem pair_corr (n : ℕ) (i p : Fin n) (hip : i ≤ p) :
    ∑ ε ∈ adm n, sgn (ε i) * sgn (ε p) =
      2 * (one2 ⬝ᵥ ((matB ^ (n - 1 - p.val) * matA ^ (p.val - i.val) * matB ^ i.val) *ᵥ e1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  set s : ℕ → Bool := fun j => decide (i.val ≤ j ∧ j < p.val) with hsdef
  have hip' : i.val ≤ p.val := hip
  have step1 : ∑ ε ∈ adm (m + 1), sgn (ε i) * sgn (ε p) = ∑ ε ∈ adm (m + 1), wt s ε := by
    apply Finset.sum_congr rfl
    intro ε _
    rw [tele ε i p hip]
  have step2 : ∑ ε ∈ adm (m + 1), wt s ε = V s m 0 + V s m 1 := by
    unfold adm V U
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ε _
    by_cases ha : IsAdmissible ε
    · generalize lastSt ε = t
      fin_cases t <;> simp [ha]
    · simp [ha]
  have hP : prodM s m = matB ^ (m - p.val) * matA ^ (p.val - i.val) * matB ^ i.val := by
    rw [prodM_eq s i.val p.val hip' (by intro j; simp [hsdef]) m]
    have := p.isLt
    rw [show min m p.val = p.val by omega, show min m i.val = i.val by omega]
  rw [step1, step2, V_eq, hP, show m + 1 - 1 - p.val = m - p.val by omega]
  generalize matB ^ (m - p.val) * matA ^ (p.val - i.val) * matB ^ i.val = P
  simp [one2, e1, dotProduct, mulVec, Fin.sum_univ_two]
  ring

namespace WAux

def Ap (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if k % 3 = 0 then !![1, 0; 0, 1] else if k % 3 = 1 then matA else !![0, 1; -1, -1]

lemma A3 : matA ^ 3 = 1 := by
  have : matA ^ 3 = matA * matA * matA := by rw [pow_succ, pow_two]
  rw [this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matA, Matrix.mul_apply, Fin.sum_univ_two]

lemma Apow (k : ℕ) : matA ^ k = Ap k := by
  have hk : k = 3 * (k / 3) + k % 3 := by omega
  have h3 : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have e1 : (3 * (k / 3) + k % 3) % 3 = k % 3 := by omega
  have e2 : matA ^ k = matA ^ (k % 3) := by
    conv_lhs => rw [hk]
    rw [pow_add, pow_mul, A3, one_pow, one_mul]
  rw [e2]
  unfold Ap
  interval_cases (k % 3)
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [matA, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

def Xe (r : ℕ) (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if r = 0 then !![2*a - b, a - b - 1; -a + 3*b + 1, -a + 2*b + 3]
  else if r = 1 then !![2*a - b - 1, a - b; -a + 3*b + 2, -a + 2*b - 1]
  else !![2*a - b + 1, a - b + 1; -a + 3*b - 3, -a + 2*b - 2]

def Ye (r : ℕ) (a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if r = 0 then !![-2*a + b + 2, a - 3*b - 1; a - b - 1, -a + 2*b + 1]
  else if r = 1 then !![-2*a + b - 1, a - 3*b; a - b + 2, -a + 2*b - 1]
  else !![-2*a + b - 1, a - 3*b + 1; a - b - 1, -a + 2*b]

def XM (M : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := ∑ k ∈ range (M + 1), matB ^ (M - k) * matA ^ k

def YM (L : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := ∑ j ∈ range L, matA ^ (j + 1) * matB ^ (L - 1 - j)

lemma XM_succ (M : ℕ) : XM (M + 1) = matB * XM M + matA ^ (M + 1) := by
  unfold XM
  rw [Finset.sum_range_succ, Finset.mul_sum, Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show M + 1 - k = (M - k) + 1 by omega, pow_succ', mul_assoc]

lemma YM_succ (L : ℕ) : YM (L + 1) = YM L * matB + matA ^ (L + 1) := by
  unfold YM
  rw [Finset.sum_range_succ, Finset.sum_mul]
  simp only [show L + 1 - 1 - L = 0 by omega, pow_zero, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show L + 1 - 1 - k = (L - 1 - k) + 1 by omega, pow_succ matB (L - 1 - k), ← mul_assoc]

lemma Xe_step (r : ℕ) (hr : r < 3) (a b : ℤ) :
    Xe ((r + 1) % 3) (a + b) a = matB * Xe r a b + (2:ℤ) • Ap (r + 1) := by
  interval_cases r <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Xe, Ap, matA, matB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Ye_step (r : ℕ) (hr : r < 3) (a b : ℤ) :
    Ye ((r + 1) % 3) (a + b) a = Ye r a b * matB + (2:ℤ) • Ap (r + 1) := by
  interval_cases r <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Ye, Ap, matA, matB, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma Ap_mod (M : ℕ) : Ap (M + 1) = Ap (M % 3 + 1) := by
  have h1 : (M % 3 + 1) % 3 = (M + 1) % 3 := by omega
  unfold Ap
  rw [h1]

lemma XM_closed (M : ℕ) : (2:ℤ) • XM M = Xe (M % 3) (Nat.fib (M + 1)) (Nat.fib M) := by
  induction M with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [XM, Xe]
  | succ M ih =>
    rw [XM_succ, smul_add, ← Matrix.mul_smul, ih, Apow, Ap_mod,
      ← Xe_step (M % 3) (Nat.mod_lt _ (by norm_num))]
    have h1 : (M + 1) % 3 = (M % 3 + 1) % 3 := by omega
    rw [h1, Nat.fib_add_two (n := M)]
    push_cast
    rw [add_comm ((Nat.fib M : ℤ))]

lemma YM_closed (L : ℕ) : (2:ℤ) • YM L = Ye (L % 3) (Nat.fib (L + 1)) (Nat.fib L) := by
  induction L with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [YM, Ye]
  | succ L ih =>
    rw [YM_succ, smul_add, ← Matrix.smul_mul, ih, Apow, Ap_mod,
      ← Ye_step (L % 3) (Nat.mod_lt _ (by norm_num))]
    have h1 : (L + 1) % 3 = (L % 3 + 1) % 3 := by omega
    rw [h1, Nat.fib_add_two (n := L)]
    push_cast
    rw [add_comm ((Nat.fib L : ℤ))]

lemma Bpow (k : ℕ) : matB ^ k =
    !![(Nat.fib (k + 1) : ℤ), (Nat.fib k : ℤ); (Nat.fib k : ℤ),
      (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ)] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [matB]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matB, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> ring

def ph (N : Matrix (Fin 2) (Fin 2) ℤ) : ℤ := N 0 0 + N 1 0

lemma ph_eq (N : Matrix (Fin 2) (Fin 2) ℤ) : one2 ⬝ᵥ (N *ᵥ e1) = ph N := by
  simp [one2, e1, dotProduct, mulVec, Fin.sum_univ_two, ph]

lemma ph_sum {ι : Type*} (s : Finset ι) (T : ι → Matrix (Fin 2) (Fin 2) ℤ) :
    ph (∑ k ∈ s, T k) = ∑ k ∈ s, ph (T k) := by
  simp [ph, Matrix.sum_apply, Finset.sum_add_distrib]

lemma ph_smul (c : ℤ) (N : Matrix (Fin 2) (Fin 2) ℤ) : ph (c • N) = c * ph N := by
  simp [ph]; ring

lemma ph_add (N P : Matrix (Fin 2) (Fin 2) ℤ) : ph (N + P) = ph N + ph P := by
  simp [ph]; ring

lemma fibZ_nat (k : ℕ) : fibZ (k : ℤ) = (Nat.fib k : ℤ) := by simp [fibZ]

lemma g_eq (m x : ℕ) : g m x = if m % 3 = 0 then (Nat.fib x : ℤ) + Nat.fib (x + 2)
    else if m % 3 = 1 then (Nat.fib (x + 1) : ℤ) - Nat.fib x else -(Nat.fib (x + 3) : ℤ) := by
  unfold g lucas
  have e0 : fibZ ((x : ℤ) + 1 - 1) = (Nat.fib x : ℤ) := by
    simp [fibZ]
  have e2 : fibZ ((x : ℤ) + 1 + 1) = (Nat.fib (x + 2) : ℤ) := by
    have : ((x : ℤ) + 1 + 1) = ((x + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [this, fibZ_nat]
  have e3 : fibZ ((x : ℤ) + 3) = (Nat.fib (x + 3) : ℤ) := by
    have : ((x : ℤ) + 3) = ((x + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this, fibZ_nat]
  have e1 : fibZ ((x : ℤ) - 1) = (Nat.fib (x + 1) : ℤ) - Nat.fib x := by
    rcases x with _ | x
    · simp [fibZ]
    · have : (((x + 1 : ℕ) : ℤ) - 1) = (x : ℤ) := by push_cast; ring
      rw [this]
      simp [fibZ, Nat.fib_add_two]
  rw [e0, e2, e3, e1]

lemma pair' (m : ℕ) (i p : Fin (m + 1)) (hip : i ≤ p) :
    ∑ ε ∈ adm (m + 1), sgn (ε i) * sgn (ε p) =
      2 * ph (matB ^ (m - p.val) * matA ^ (p.val - i.val) * matB ^ i.val) := by
  rw [pair_corr (m + 1) i p hip, ← ph_eq]
  simp only [Nat.add_sub_cancel]

def Wt (m i p : ℕ) : ℤ :=
  if i ≤ p then 2 * ph (matB ^ (m - p) * matA ^ (p - i) * matB ^ i)
  else 2 * ph (matB ^ (m - i) * matA ^ (i - p) * matB ^ p)

lemma W_split (m : ℕ) (i : Fin (m + 1)) :
    W (m + 1) i = ∑ p ∈ range (m + 1), Wt m i.val p := by
  have h1 : W (m + 1) i = ∑ p : Fin (m + 1), ∑ ε ∈ adm (m + 1), sgn (ε i) * sgn (ε p) := by
    unfold W surplus
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ε _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun p => Wt m i.val p) (m + 1)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : i ≤ p
  · rw [pair' m i p h]
    unfold Wt
    rw [if_pos (show i.val ≤ p.val from h)]
  · have h' : p ≤ i := le_of_lt (not_le.mp h)
    have h'' : ¬ (i.val ≤ p.val) := h
    unfold Wt
    rw [if_neg h'', ← pair' m p i h']
    apply Finset.sum_congr rfl
    intro ε _
    ring

lemma final_id (L M : ℕ) :
    ph (Xe (M % 3) (Nat.fib (M + 1)) (Nat.fib M) * matB ^ L) +
      ph (matB ^ M * Ye (L % 3) (Nat.fib (L + 1)) (Nat.fib L)) =
    2 * (Nat.fib L : ℤ) * Nat.fib M + g M L + g L M := by
  rw [Bpow, Bpow, g_eq, g_eq]
  have hL2 : Nat.fib (L + 2) = Nat.fib L + Nat.fib (L + 1) := Nat.fib_add_two
  have hL3 : Nat.fib (L + 3) = Nat.fib (L + 1) + Nat.fib (L + 2) := Nat.fib_add_two
  have hM2 : Nat.fib (M + 2) = Nat.fib M + Nat.fib (M + 1) := Nat.fib_add_two
  have hM3 : Nat.fib (M + 3) = Nat.fib (M + 1) + Nat.fib (M + 2) := Nat.fib_add_two
  rcases (by omega : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2) with h | h | h <;>
  rcases (by omega : L % 3 = 0 ∨ L % 3 = 1 ∨ L % 3 = 2) with h' | h' | h' <;>
  simp [Xe, Ye, ph, h, h', Matrix.mul_apply, Fin.sum_univ_two, hL2, hL3, hM2, hM3] <;> ring

lemma W_nat (m i : ℕ) (hi : i ≤ m) :
    W (m + 1) ⟨i, by omega⟩ = 2 * (Nat.fib i : ℤ) * Nat.fib (m - i) +
      g (m - i) i + g i (m - i) := by
  rw [W_split]
  simp only
  rw [← Finset.sum_range_add_sum_Ico (Wt m i) (show i ≤ m + 1 by omega)]
  have hA : ∑ p ∈ Ico i (m + 1), Wt m i p = ph ((2:ℤ) • (XM (m - i) * matB ^ i)) := by
    rw [Finset.sum_Ico_eq_sum_range, show m + 1 - i = (m - i) + 1 by omega]
    unfold XM
    rw [Finset.sum_mul, ph_smul, ph_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    unfold Wt
    rw [if_pos (by omega), show m - (i + k) = m - i - k by omega,
      show i + k - i = k by omega]
  have hB : ∑ p ∈ range i, Wt m i p = ph ((2:ℤ) • (matB ^ (m - i) * YM i)) := by
    rw [← Finset.sum_range_reflect (Wt m i) i]
    unfold YM
    rw [Finset.mul_sum, ph_smul, ph_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    unfold Wt
    rw [if_neg (by omega), show i - (i - 1 - k) = k + 1 by omega, mul_assoc]
  have e1 : (2:ℤ) • (XM (m - i) * matB ^ i) = ((2:ℤ) • XM (m - i)) * matB ^ i :=
    (Matrix.smul_mul _ _ _).symm
  have e2 : (2:ℤ) • (matB ^ (m - i) * YM i) = matB ^ (m - i) * ((2:ℤ) • YM i) :=
    (Matrix.mul_smul _ _ _).symm
  rw [hA, hB, e1, e2, XM_closed, YM_closed, add_comm,
    final_id i (m - i)]
end WAux

open WAux in
theorem W_formula (n : ℕ) (i : Fin n) :
    W n i = 2 * fibZ i.val * fibZ (n - 1 - i.val) + g (n - 1 - i.val) i.val +
      g i.val (n - 1 - i.val) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
  have hi : i.val ≤ m := by have := i.isLt; omega
  have h := W_nat m i.val hi
  have e : (((m + 1 : ℕ) : ℤ) - 1 - (i.val : ℤ)) = ((m - i.val : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hi]; ring
  simp only [Fin.eta] at h
  rw [h, e, fibZ_nat, fibZ_nat, show m + 1 - 1 - i.val = m - i.val by omega]
end Miyadera2026


-- Platform entry point: restates the target verbatim.
namespace Miyadera2026
open Finset Matrix

theorem _root_.solution (n : ℕ) (i : Fin n) :
    W n i = 2 * fibZ i.val * fibZ (n - 1 - i.val) + g (n - 1 - i.val) i.val +
      g i.val (n - 1 - i.val) := by
  apply @Miyadera2026.W_formula <;> assumption

end Miyadera2026
