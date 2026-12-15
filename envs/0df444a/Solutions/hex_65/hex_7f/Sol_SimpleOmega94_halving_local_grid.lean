-- Prove2me | solution 1 for SimpleOmega94.halving_local_grid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T05:16:02.258315+00:00
-- url     : https://prove2.me/submissions/9aa59032-188a-414d-8e0f-c2252f6fd1c9

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94
namespace HalvingLocalGrid

/-! ## Section 1: `P`-Bit Ceiling-Rounded Hypercube Average (`approxAvgP`) -/

private def approxAvgStep {μ : ℕ} (k : ℕ) (f : (Fin μ → Bool) → ℕ) : (Fin μ → Bool) → ℕ :=
  fun x =>
    if _hk : k < μ then
      let x' : Fin μ → Bool := fun j => if j.1 = k then !x j else x j
      (f x + f x' + 1) / 2
    else f x

private def approxAvgIter {μ : ℕ} (P : ℕ) (f : (Fin μ → Bool) → ℕ) : ℕ → (Fin μ → Bool) → ℕ :=
  Nat.rec (fun x => f x * 2 ^ P) (fun k prev => approxAvgStep k prev)

private def approxAvgP {μ : ℕ} (P : ℕ) (f : (Fin μ → Bool) → ℕ) : ℕ :=
  approxAvgIter P f μ (fun _ => false)

private lemma approxAvgIter_le {μ P M : ℕ} {f : (Fin μ → Bool) → ℕ}
    (hf : ∀ x, f x ≤ M) :
    ∀ k x, approxAvgIter P f k x ≤ M * 2 ^ P
  | 0, x => Nat.mul_le_mul_right _ (hf x)
  | k + 1, x => by
    change approxAvgStep k (approxAvgIter P f k) x ≤ M * 2 ^ P
    dsimp only [approxAvgStep]
    split_ifs with hk
    · have h1 := approxAvgIter_le (P := P) hf k x
      have h2 := approxAvgIter_le (P := P) hf k (fun j => if j.1 = k then !x j else x j)
      omega
    · exact approxAvgIter_le (P := P) hf k x

private lemma approxAvgIter_const_low {μ P : ℕ} (f : (Fin μ → Bool) → ℕ) :
    ∀ (k : ℕ) (x y : Fin μ → Bool),
      (∀ j : Fin μ, k ≤ j.1 → x j = y j) →
      approxAvgIter P f k x = approxAvgIter P f k y
  | 0, x, y, h => by
    have hxy : x = y := funext fun j => h j (Nat.zero_le _)
    rw [hxy]
  | k + 1, x, y, h => by
    change approxAvgStep k (approxAvgIter P f k) x = approxAvgStep k (approxAvgIter P f k) y
    dsimp only [approxAvgStep]
    split_ifs with hk
    · let fx : Fin μ → Bool := fun j => if j.1 = k then !x j else x j
      let fy : Fin μ → Bool := fun j => if j.1 = k then !y j else y j
      by_cases hbit : x ⟨k, hk⟩ = y ⟨k, hk⟩
      · have hxy : ∀ j : Fin μ, k ≤ j.1 → x j = y j := by
          intro j hj
          by_cases heq : j.1 = k
          · have hje : j = ⟨k, hk⟩ := Fin.ext heq; rw [hje]; exact hbit
          · exact h j (by omega)
        have hfx : ∀ j : Fin μ, k ≤ j.1 → fx j = fy j := by
          intro j hj
          dsimp only [fx, fy]
          split_ifs with heq
          · have hje : j = ⟨k, hk⟩ := Fin.ext heq; rw [hje, hbit]
          · exact h j (by omega)
        rw [approxAvgIter_const_low f k x y hxy, approxAvgIter_const_low f k fx fy hfx]
      · have hne : (!x ⟨k, hk⟩) = y ⟨k, hk⟩ := by cases hx : x ⟨k, hk⟩ <;> cases hy : y ⟨k, hk⟩ <;> simp_all
        have hne' : x ⟨k, hk⟩ = (!y ⟨k, hk⟩) := by cases hx : x ⟨k, hk⟩ <;> cases hy : y ⟨k, hk⟩ <;> simp_all
        have h1 : ∀ j : Fin μ, k ≤ j.1 → x j = fy j := by
          intro j hj; dsimp only [fy]
          split_ifs with heq
          · have hje : j = ⟨k, hk⟩ := Fin.ext heq; rw [hje]; exact hne'
          · exact h j (by omega)
        have h2 : ∀ j : Fin μ, k ≤ j.1 → fx j = y j := by
          intro j hj; dsimp only [fx]
          split_ifs with heq
          · have hje : j = ⟨k, hk⟩ := Fin.ext heq; rw [hje]; exact hne
          · exact h j (by omega)
        rw [approxAvgIter_const_low f k x fy h1, approxAvgIter_const_low f k fx y h2,
            Nat.add_comm (approxAvgIter P f k fy) (approxAvgIter P f k y)]
    · exact approxAvgIter_const_low f k x y (fun j hj => h j (by omega))

private lemma approxAvgIter_eq_approxAvgP {μ P : ℕ} (f : (Fin μ → Bool) → ℕ) (x : Fin μ → Bool) :
    approxAvgIter P f μ x = approxAvgP P f :=
  approxAvgIter_const_low f μ x (fun _ => false) (fun j hj => absurd hj (Nat.not_le_of_lt j.2))

private lemma sum_approxAvgStep {μ : ℕ} (k : ℕ) (g : (Fin μ → Bool) → ℕ) :
    (∑ x : Fin μ → Bool, g x) ≤ (∑ x : Fin μ → Bool, approxAvgStep k g x) ∧
    2 * (∑ x : Fin μ → Bool, approxAvgStep k g x) ≤ 2 * (∑ x : Fin μ → Bool, g x) + 2 ^ μ := by
  by_cases hk : k < μ
  · let flip : (Fin μ → Bool) ≃ (Fin μ → Bool) :=
      ⟨fun x j => if j.1 = k then !x j else x j,
       fun x j => if j.1 = k then !x j else x j,
       fun x => funext fun j => by dsimp only; split_ifs <;> simp,
       fun x => funext fun j => by dsimp only; split_ifs <;> simp⟩
    have hsumFlip : (∑ x : Fin μ → Bool, g (flip x)) = ∑ x : Fin μ → Bool, g x :=
      Equiv.sum_comp flip g
    have hcard : (∑ _x : Fin μ → Bool, (1 : ℕ)) = 2 ^ μ := by
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool]
    have hlo : 2 * (∑ x : Fin μ → Bool, g x) ≤ 2 * (∑ x : Fin μ → Bool, approxAvgStep k g x) := by
      calc 2 * (∑ x : Fin μ → Bool, g x)
          = (∑ x : Fin μ → Bool, g x) + (∑ x : Fin μ → Bool, g (flip x)) := by rw [hsumFlip, two_mul]
        _ = ∑ x : Fin μ → Bool, (g x + g (flip x)) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ x : Fin μ → Bool, (2 * approxAvgStep k g x) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hfx : flip x = fun j => if j.1 = k then !x j else x j := rfl
            rw [hfx]; dsimp only [approxAvgStep]; rw [dif_pos hk]; omega
        _ = 2 * (∑ x : Fin μ → Bool, approxAvgStep k g x) := (Finset.mul_sum ..).symm
    have hhi : 2 * (∑ x : Fin μ → Bool, approxAvgStep k g x) ≤ 2 * (∑ x : Fin μ → Bool, g x) + 2 ^ μ := by
      calc 2 * (∑ x : Fin μ → Bool, approxAvgStep k g x)
          = ∑ x : Fin μ → Bool, (2 * approxAvgStep k g x) := Finset.mul_sum ..
        _ ≤ ∑ x : Fin μ → Bool, (g x + g (flip x) + 1) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hfx : flip x = fun j => if j.1 = k then !x j else x j := rfl
            rw [hfx]; dsimp only [approxAvgStep]; rw [dif_pos hk]; omega
        _ = (∑ x : Fin μ → Bool, g x) + (∑ x : Fin μ → Bool, g (flip x)) + (∑ _x : Fin μ → Bool, (1 : ℕ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = 2 * (∑ x : Fin μ → Bool, g x) + 2 ^ μ := by rw [hsumFlip, hcard, two_mul]
    exact ⟨by omega, hhi⟩
  · have heq : approxAvgStep k g = g := funext fun x => by simp [approxAvgStep, hk]
    rw [heq]; have := Nat.two_pow_pos μ; omega

private lemma sum_approxAvgIter {μ P : ℕ} (f : (Fin μ → Bool) → ℕ) :
    ∀ k, (∑ x : Fin μ → Bool, f x) * 2 ^ P ≤ (∑ x : Fin μ → Bool, approxAvgIter P f k x) ∧
         2 * (∑ x : Fin μ → Bool, approxAvgIter P f k x) ≤
           2 * ((∑ x : Fin μ → Bool, f x) * 2 ^ P) + k * 2 ^ μ
  | 0 => by
    have h0 : (∑ x : Fin μ → Bool, approxAvgIter P f 0 x) = (∑ x : Fin μ → Bool, f x) * 2 ^ P := by
      change (∑ x : Fin μ → Bool, f x * 2 ^ P) = _; rw [Finset.sum_mul]
    rw [h0]; simp
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := sum_approxAvgIter f k
    obtain ⟨hs1, hs2⟩ := sum_approxAvgStep k (approxAvgIter P f k)
    change _ ≤ (∑ x, approxAvgStep k (approxAvgIter P f k) x) ∧
           2 * (∑ x, approxAvgStep k (approxAvgIter P f k) x) ≤ _
    refine ⟨le_trans ih1 hs1, ?_⟩
    have hmul : (k + 1) * 2 ^ μ = k * 2 ^ μ + 2 ^ μ := by ring
    omega

private lemma clause1_approxAvgP (μ P M : ℕ) (f : (Fin μ → Bool) → ℕ) (hf : ∀ x, f x ≤ M) :
    (∀ k x, approxAvgIter P f k x ≤ M * 2 ^ P) ∧
    (∀ x, approxAvgIter P f μ x = approxAvgP P f) ∧
    (∑ x : Fin μ → Bool, f x) * 2 ^ P ≤ 2 ^ μ * approxAvgP P f ∧
    2 * (2 ^ μ * approxAvgP P f) ≤ 2 * ((∑ x : Fin μ → Bool, f x) * 2 ^ P) + μ * 2 ^ μ := by
  have hconst := approxAvgIter_eq_approxAvgP (P := P) f
  have hsum : (∑ x : Fin μ → Bool, approxAvgIter P f μ x) = 2 ^ μ * approxAvgP P f := by
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      smul_eq_mul]
    simp
  obtain ⟨h1, h2⟩ := sum_approxAvgIter (P := P) f μ
  rw [hsum] at h1 h2
  exact ⟨approxAvgIter_le hf, hconst, h1, h2⟩

/-! ## Section 2: Midpoint Colony Bijection (`yMid` / `jOfYMid` / `pOfYMid`) -/

private def yMid (ϱ j p : ℕ) : ℕ := (2 * p + 1) * 2 ^ (ϱ - 1 - j)
private def ctzUp (ϱ y : ℕ) : ℕ := ((List.range ϱ).find? (fun k => Nat.testBit y k)).getD 0
private def jOfYMid (ϱ y : ℕ) : ℕ := ϱ - 1 - ctzUp ϱ y
private def pOfYMid (ϱ y : ℕ) : ℕ := (y >>> ctzUp ϱ y) / 2

private lemma list_range_find_eq_some {n k : ℕ} {p : ℕ → Bool}
    (hk : k < n) (hpk : p k = true) (hprev : ∀ m, m < k → p m = false) :
    (List.range n).find? p = some k := by
  rw [List.find?_eq_some_iff_append]
  refine ⟨hpk, List.range k, (List.range n).drop (k + 1), ?_, fun m hm => ?_⟩
  · have h1 : List.range n = List.range (k + 1) ++ (List.range n).drop (k + 1) := by
      have : List.range (k + 1) = (List.range n).take (k + 1) := by
        rw [List.take_range]; simp [Nat.min_eq_left (Nat.succ_le_of_lt hk)]
      rw [this, List.take_append_drop]
    conv_lhs => rw [h1, List.range_succ, List.append_assoc]
    rfl
  · rw [List.mem_range] at hm; simp [hprev m hm]

private lemma testBit_mul_two_pow (a k m : ℕ) :
    Nat.testBit (a * 2 ^ k) m = if m < k then false else Nat.testBit a (m - k) := by
  rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases h : m < k
  · simp [h, Nat.not_le_of_lt h]
  · simp [h, Nat.le_of_not_lt h]

private lemma clause2_yMid (ϱ : ℕ) (_hϱ : 1 ≤ ϱ) :
    (∀ j p, j < ϱ → p < 2 ^ j →
      1 ≤ yMid ϱ j p ∧ yMid ϱ j p < 2 ^ ϱ ∧
      yMid ϱ j p >>> (ϱ - j) = p ∧
      jOfYMid ϱ (yMid ϱ j p) = j ∧ pOfYMid ϱ (yMid ϱ j p) = p) ∧
    (∀ y, 1 ≤ y → y < 2 ^ ϱ →
      jOfYMid ϱ y < ϱ ∧ pOfYMid ϱ y < 2 ^ (jOfYMid ϱ y) ∧
      yMid ϱ (jOfYMid ϱ y) (pOfYMid ϱ y) = y) := by
  constructor
  · intro j p hj hp
    set k := ϱ - 1 - j
    have hk : k < ϱ := by omega
    have hjk : j + 1 + k = ϱ := by omega
    have hpos : 1 ≤ yMid ϱ j p := by
      dsimp only [yMid]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    have hlt : yMid ϱ j p < 2 ^ ϱ := by
      dsimp only [yMid]
      have h1 : 2 * p + 1 < 2 ^ (j + 1) := by rw [pow_succ]; omega
      calc (2 * p + 1) * 2 ^ k < 2 ^ (j + 1) * 2 ^ k := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k)
        _ = 2 ^ (j + 1 + k) := (pow_add 2 (j + 1) k).symm
        _ = 2 ^ ϱ := by rw [hjk]
    have hshr : yMid ϱ j p >>> (ϱ - j) = p := by
      dsimp only [yMid]
      rw [Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (ϱ - j) = 2 * 2 ^ k := by
        have heq : ϱ - j = k + 1 := by omega
        rw [heq, pow_succ, mul_comm]
      rw [hpow, Nat.mul_comm 2 (2 ^ k), ← Nat.div_div_eq_div_mul,
          Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      omega
    have hctz : ctzUp ϱ (yMid ϱ j p) = k := by
      dsimp only [ctzUp, yMid]
      have hfind : (List.range ϱ).find? (fun m => Nat.testBit ((2 * p + 1) * 2 ^ k) m) = some k := by
        refine list_range_find_eq_some hk ?_ (fun m hm => ?_)
        · rw [testBit_mul_two_pow, if_neg (Nat.lt_irrefl k), Nat.sub_self, Nat.testBit_zero]
          simp
        · rw [testBit_mul_two_pow, if_pos hm]
      rw [hfind]; rfl
    have hjEq : jOfYMid ϱ (yMid ϱ j p) = j := by dsimp only [jOfYMid]; rw [hctz]; omega
    have hpEq : pOfYMid ϱ (yMid ϱ j p) = p := by
      dsimp only [pOfYMid]; rw [hctz]; dsimp only [yMid]
      rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]; omega
    exact ⟨hpos, hlt, hshr, hjEq, hpEq⟩
  · intro y hy1 hyLt
    have hex : ∃ m ∈ List.range ϱ, Nat.testBit y m = true := by
      by_contra hall
      push Not at hall
      have hy0 : y = 0 := by
        apply Nat.eq_of_testBit_eq; intro m
        rw [Nat.zero_testBit]
        by_cases hm : m < ϱ
        · exact Bool.eq_false_iff.mpr (hall m (List.mem_range.mpr hm))
        · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hyLt (Nat.pow_le_pow_right (by omega) (by omega)))
      omega
    have hne : ((List.range ϱ).find? (fun m => Nat.testBit y m)).isSome = true := by
      rw [List.find?_isSome]; exact hex
    rcases Option.isSome_iff_exists.mp hne with ⟨k, hfind⟩
    have hmem := List.mem_of_find?_eq_some hfind
    have hkLt : k < ϱ := List.mem_range.mp hmem
    have hbitk : Nat.testBit y k = true := List.find?_some hfind
    have hprev : ∀ m, m < k → Nat.testBit y m = false := by
      intro m hm
      have hne' := List.find?_eq_some_iff_append.mp hfind
      rcases hne' with ⟨_, xs, ys, hsplit, hfalse⟩
      have hxs : m ∈ xs := by
        have hlen : xs.length = k := by
          have hsub : xs ++ k :: ys = List.range ϱ := hsplit.symm
          have hget : (List.range ϱ)[xs.length]'(by rw [← hsub]; simp) = k := by
            simp [← hsub]
          rw [List.getElem_range] at hget; exact hget
        have htake : xs = List.range k := by
          have htake1 : xs = (List.range ϱ).take xs.length := by
            rw [hsplit, List.take_left]
          rw [htake1, hlen, List.take_range, Nat.min_eq_left (Nat.le_of_lt hkLt)]
        rw [htake, List.mem_range]; exact hm
      exact Bool.eq_false_iff.mpr (by simpa using hfalse m hxs)
    have hctz : ctzUp ϱ y = k := by dsimp only [ctzUp]; rw [hfind]; rfl
    have hmod : y % 2 ^ k = 0 := by
      apply Nat.eq_of_testBit_eq; intro m
      rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
      by_cases hm : m < k
      · simp [hm, hprev m hm]
      · simp [hm]
    have hodd : (y / 2 ^ k) % 2 = 1 := by
      have htb := hbitk
      rw [Nat.testBit_eq_decide_div_mod_eq] at htb
      simpa [Nat.shiftRight_eq_div_pow] using htb
    have hjLt : jOfYMid ϱ y < ϱ := by dsimp only [jOfYMid]; rw [hctz]; omega
    have hyEq : yMid ϱ (jOfYMid ϱ y) (pOfYMid ϱ y) = y := by
      dsimp only [yMid, jOfYMid, pOfYMid]; rw [hctz, Nat.shiftRight_eq_div_pow]
      have hkEq : ϱ - 1 - (ϱ - 1 - k) = k := by omega
      rw [hkEq]
      have h1 : 2 * ((y / 2 ^ k) / 2) + 1 = y / 2 ^ k := by omega
      rw [h1]
      have h2 := Nat.div_add_mod y (2 ^ k)
      rw [hmod, Nat.add_zero, Nat.mul_comm] at h2
      exact h2
    have hpLt : pOfYMid ϱ y < 2 ^ (jOfYMid ϱ y) := by
      dsimp only [jOfYMid, pOfYMid]; rw [hctz, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (ϱ - 1 - k) * 2 ^ k * 2 = 2 ^ ϱ := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have h1 : (2 * ((y / 2 ^ k) / 2) + 1) * 2 ^ k = y := by
        have : 2 * ((y / 2 ^ k) / 2) + 1 = y / 2 ^ k := by omega
        rw [this]
        have h2 := Nat.div_add_mod y (2 ^ k)
        rw [hmod, Nat.add_zero, Nat.mul_comm] at h2; exact h2
      by_contra hge
      push Not at hge
      have hmul : 2 ^ ϱ ≤ (2 * ((y / 2 ^ k) / 2) + 1) * 2 ^ k := by
        have hstep : 2 * 2 ^ (ϱ - 1 - k) ≤ 2 * ((y / 2 ^ k) / 2) + 1 := by omega
        calc 2 ^ ϱ = 2 ^ (ϱ - 1 - k) * 2 ^ k * 2 := hpow.symm
          _ = (2 * 2 ^ (ϱ - 1 - k)) * 2 ^ k := by ring
          _ ≤ (2 * ((y / 2 ^ k) / 2) + 1) * 2 ^ k := Nat.mul_le_mul_right _ hstep
      omega
    exact ⟨hjLt, hpLt, hyEq⟩

/-! ## Section 3: Hypercube Parallel Prefix & Colony Sum (`hypPrefIter`) -/

private def hypPrefStep (ϱ : ℕ) (αPerm αInv : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (colDepth : Fin (2 ^ ϱ) → ℕ) (k : ℕ)
    (st : Fin (2 ^ ϱ) → ℕ × ℕ) (i : Fin (2 ^ ϱ)) : ℕ × ℕ :=
  if hk : k < ϱ then
    if k < ϱ - colDepth i then
      let s : Fin (2 ^ ϱ) := αInv ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two hk⟩
      let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ s.1, Nat.xor_lt_two_pow i.2 s.2⟩
      let cur := st i
      let sib := st i'
      (cur.1 + sib.1, if Nat.testBit (αPerm i).1 k then cur.2 + sib.1 else cur.2)
    else st i
  else st i

private def hypPrefIter (ϱ : ℕ) (αPerm αInv : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
    (colDepth : Fin (2 ^ ϱ) → ℕ) (val : Fin (2 ^ ϱ) → ℕ) : ℕ → Fin (2 ^ ϱ) → ℕ × ℕ :=
  Nat.rec (fun i => (val i, 0)) (fun k prev => hypPrefStep ϱ αPerm αInv colDepth k prev)

private lemma nat_shr_succ_iff (a b k : ℕ) :
    a >>> (k + 1) = b >>> (k + 1) ↔
      (a >>> k = b >>> k) ∨ (a >>> k = (b ^^^ 2 ^ k) >>> k) := by
  have hbit : ∀ x y m, (x >>> m = y >>> m) ↔ ∀ t, Nat.testBit x (m + t) = Nat.testBit y (m + t) := by
    intro x y m
    constructor
    · intro h t; have := congrArg (fun z => Nat.testBit z t) h
      simpa [Nat.testBit_shiftRight] using this
    · intro h; apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight]; exact h t
  rw [hbit a b (k + 1), hbit a b k, hbit a (b ^^^ 2 ^ k) k]
  constructor
  · intro h
    by_cases hbk : Nat.testBit a k = Nat.testBit b k
    · left; intro t; cases t with
      | zero => simpa using hbk
      | succ t => have := h t; simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
    · right; intro t; cases t with
      | zero =>
        rw [Nat.add_zero, Nat.testBit_xor, Nat.testBit_two_pow_self]
        cases ha : Nat.testBit a k <;> cases hb : Nat.testBit b k <;> simp_all
      | succ t =>
        rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega : k ≠ k + (t + 1)), Bool.xor_false]
        have := h t; simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
  · rintro (h | h) t
    · have := h (t + 1); simpa [Nat.add_assoc, Nat.add_comm 1 t] using this
    · have := h (t + 1)
      rw [Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega : k ≠ k + (t + 1)), Bool.xor_false] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 t] using this

private lemma nat_lt_of_shr_eq_xor_two_pow {a b k : ℕ}
    (h : a >>> k = (b ^^^ 2 ^ k) >>> k) :
    a < b ↔ Nat.testBit b k = true := by
  have hhi : ∀ m, k < m → Nat.testBit a m = Nat.testBit b m := by
    intro m hm
    have h1 := congrArg (fun z => Nat.testBit z (m - k)) h
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_sub_cancel' (Nat.le_of_lt hm),
        Nat.testBit_xor, Nat.testBit_two_pow_of_ne (by omega), Bool.xor_false] at h1
    exact h1
  have hk_ne : Nat.testBit a k = !Nat.testBit b k := by
    have h1 := congrArg (fun z => Nat.testBit z 0) h
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_zero, Nat.testBit_xor,
        Nat.testBit_two_pow_self] at h1
    simpa using h1
  have hdiv : a / 2 ^ (k + 1) = b / 2 ^ (k + 1) := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    exact hhi (k + 1 + t) (by omega)
  have hdecompA : a = (a / 2 ^ (k + 1)) * 2 ^ (k + 1) + (if Nat.testBit a k then 2 ^ k else 0) + a % 2 ^ k := by
    have h1 := Nat.div_add_mod a (2 ^ (k + 1))
    have h2 : a % 2 ^ (k + 1) = (if Nat.testBit a k then 2 ^ k else 0) + a % 2 ^ k := by
      have h3 : a % 2 ^ (k + 1) = ((a / 2 ^ k) % 2) * 2 ^ k + a % 2 ^ k := by
        have hdm := Nat.div_add_mod (a % (2 ^ k * 2)) (2 ^ k)
        rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.mul_comm] at hdm
        rw [pow_succ]; exact hdm.symm
      rw [h3, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with hm | hm <;> simp [hm]
    rw [Nat.add_assoc, ← h2, Nat.mul_comm]; exact h1.symm
  have hdecompB : b = (b / 2 ^ (k + 1)) * 2 ^ (k + 1) + (if Nat.testBit b k then 2 ^ k else 0) + b % 2 ^ k := by
    have h1 := Nat.div_add_mod b (2 ^ (k + 1))
    have h2 : b % 2 ^ (k + 1) = (if Nat.testBit b k then 2 ^ k else 0) + b % 2 ^ k := by
      have h3 : b % 2 ^ (k + 1) = ((b / 2 ^ k) % 2) * 2 ^ k + b % 2 ^ k := by
        have hdm := Nat.div_add_mod (b % (2 ^ k * 2)) (2 ^ k)
        rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.mul_comm] at hdm
        rw [pow_succ]; exact hdm.symm
      rw [h3, Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ k) with hm | hm <;> simp [hm]
    rw [Nat.add_assoc, ← h2, Nat.mul_comm]; exact h1.symm
  have haM : a % 2 ^ k < 2 ^ k := Nat.mod_lt a (Nat.two_pow_pos k)
  have hbM : b % 2 ^ k < 2 ^ k := Nat.mod_lt b (Nat.two_pow_pos k)
  have hq : (a / 2 ^ (k + 1)) * 2 ^ (k + 1) = (b / 2 ^ (k + 1)) * 2 ^ (k + 1) := congrArg (· * 2 ^ (k + 1)) hdiv
  cases hb : Nat.testBit b k
  · simp only [Bool.false_eq_true, iff_false]
    rw [hb] at hk_ne; simp only [Bool.not_false] at hk_ne
    rw [hk_ne, if_pos rfl] at hdecompA; rw [hb, if_neg Bool.false_ne_true] at hdecompB
    omega
  · simp only [iff_true]
    rw [hb] at hk_ne; simp only [Bool.not_true] at hk_ne
    rw [hk_ne, if_neg Bool.false_ne_true] at hdecompA; rw [hb, if_pos rfl] at hdecompB
    omega

private lemma hypPrefIter_inv (ϱ : ℕ) (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (colDepth : Fin (2 ^ ϱ) → ℕ) (val : Fin (2 ^ ϱ) → ℕ)
    (hlin : ∀ i₁ i₂ : Fin (2 ^ ϱ),
      (αPerm ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 = (αPerm i₁).1 ^^^ (αPerm i₂).1)
    (_hdep : ∀ i, colDepth i ≤ ϱ)
    (hconst : ∀ i i', (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i) →
      colDepth i' = colDepth i) :
    ∀ k, k ≤ ϱ → ∀ i : Fin (2 ^ ϱ),
      let d := min k (ϱ - colDepth i)
      (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k i).1 =
        (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
            (αPerm i').1 >>> d = (αPerm i).1 >>> d), val i') ∧
      (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k i).2 =
        (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
            (αPerm i').1 >>> d = (αPerm i).1 >>> d ∧ (αPerm i').1 < (αPerm i).1), val i') := by
  intro k
  induction k with
  | zero =>
    intro _ i
    have hfilt1 : Finset.univ.filter (fun i' : Fin (2 ^ ϱ) => (αPerm i').1 >>> 0 = (αPerm i).1 >>> 0) = {i} := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.shiftRight_zero,
        Finset.mem_singleton]
      exact ⟨fun h => αPerm.injective (Fin.ext h), fun h => by rw [h]⟩
    have hfilt2 : Finset.univ.filter (fun i' : Fin (2 ^ ϱ) => (αPerm i').1 >>> 0 = (αPerm i).1 >>> 0 ∧ (αPerm i').1 < (αPerm i).1) = ∅ := by
      ext i'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.shiftRight_zero,
        Finset.notMem_empty, iff_false, not_and]
      intro h; omega
    change (val i, 0).1 = _ ∧ (val i, 0).2 = _
    dsimp only
    rw [Nat.zero_min, hfilt1, hfilt2]; simp
  | succ k ih =>
    intro hk1 i
    have hk : k < ϱ := by omega
    obtain ⟨ih1, ih2⟩ := ih (by omega) i
    change (hypPrefStep ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth k
              (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k) i).1 = _ ∧
           (hypPrefStep ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth k
              (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k) i).2 = _
    dsimp only [hypPrefStep]
    rw [dif_pos hk]
    by_cases hlt : k < ϱ - colDepth i
    · rw [if_pos hlt]
      set s : Fin (2 ^ ϱ) := αPerm.symm ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two hk⟩
      set i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ s.1, Nat.xor_lt_two_pow i.2 s.2⟩
      have hα' : (αPerm i').1 = (αPerm i).1 ^^^ 2 ^ k := by
        rw [hlin i s]
        have hs : αPerm s = ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two hk⟩ := αPerm.apply_symm_apply _
        rw [hs]
      have hcol' : colDepth i' = colDepth i := by
        apply hconst i i'
        apply Nat.eq_of_testBit_eq; intro t
        rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, hα', Nat.testBit_xor,
            Nat.testBit_two_pow_of_ne (by omega : k ≠ ϱ - colDepth i + t), Bool.xor_false]
      obtain ⟨ih1', ih2'⟩ := ih (by omega) i'
      have hd1 : min k (ϱ - colDepth i) = k := Nat.min_eq_left (Nat.le_of_lt hlt)
      have hd1' : min k (ϱ - colDepth i') = k := by rw [hcol']; exact hd1
      have hd2 : min (k + 1) (ϱ - colDepth i) = k + 1 := Nat.min_eq_left hlt
      rw [hd1] at ih1 ih2; rw [hd1'] at ih1'; rw [hd2]
      let S1 := Finset.univ.filter (fun j : Fin (2 ^ ϱ) => (αPerm j).1 >>> k = (αPerm i).1 >>> k)
      let S2 := Finset.univ.filter (fun j : Fin (2 ^ ϱ) => (αPerm j).1 >>> k = (αPerm i').1 >>> k)
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        have h1 := (Finset.mem_filter.mp hj1).2
        have h2 := (Finset.mem_filter.mp hj2).2
        have heq : (αPerm i).1 >>> k = (αPerm i').1 >>> k := h1.symm.trans h2
        have htb := congrArg (fun z => Nat.testBit z 0) heq
        rw [Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_zero, hα', Nat.testBit_xor,
            Nat.testBit_two_pow_self] at htb
        cases hb : Nat.testBit (αPerm i).1 k <;> simp [hb] at htb
      have hunion : Finset.univ.filter (fun j : Fin (2 ^ ϱ) => (αPerm j).1 >>> (k + 1) = (αPerm i).1 >>> (k + 1)) = S1 ∪ S2 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2, hα']
        exact nat_shr_succ_iff (αPerm j).1 (αPerm i).1 k
      constructor
      · rw [ih1, ih1', hunion, Finset.sum_union hdisj]
      · dsimp only
        rw [ih2, ih1']
        let P1 := Finset.univ.filter (fun j : Fin (2 ^ ϱ) => (αPerm j).1 >>> k = (αPerm i).1 >>> k ∧ (αPerm j).1 < (αPerm i).1)
        by_cases htb : Nat.testBit (αPerm i).1 k = true
        · rw [if_pos htb]
          have hPunion : Finset.univ.filter (fun j : Fin (2 ^ ϱ) =>
              (αPerm j).1 >>> (k + 1) = (αPerm i).1 >>> (k + 1) ∧ (αPerm j).1 < (αPerm i).1) = P1 ∪ S2 := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, P1, S2, hα']
            rw [nat_shr_succ_iff]
            constructor
            · rintro ⟨h | h, hltj⟩
              · exact Or.inl ⟨h, hltj⟩
              · exact Or.inr h
            · rintro (⟨h, hltj⟩ | h)
              · exact ⟨Or.inl h, hltj⟩
              · exact ⟨Or.inr h, (nat_lt_of_shr_eq_xor_two_pow h).mpr htb⟩
          have hdisjP : Disjoint P1 S2 := Disjoint.mono_left (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1, S1] at hj ⊢; exact hj.1) hdisj
          rw [hPunion, Finset.sum_union hdisjP]
        · rw [if_neg htb]
          have hPeq : Finset.univ.filter (fun j : Fin (2 ^ ϱ) =>
              (αPerm j).1 >>> (k + 1) = (αPerm i).1 >>> (k + 1) ∧ (αPerm j).1 < (αPerm i).1) = P1 := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1]
            rw [nat_shr_succ_iff]
            constructor
            · rintro ⟨h | h, hltj⟩
              · exact ⟨h, hltj⟩
              · exact absurd ((nat_lt_of_shr_eq_xor_two_pow h).mp hltj) htb
            · rintro ⟨h, hltj⟩; exact ⟨Or.inl h, hltj⟩
          rw [hPeq]
    · rw [if_neg hlt]
      have hd : min (k + 1) (ϱ - colDepth i) = min k (ϱ - colDepth i) := by omega
      rw [hd]; exact ⟨ih1, ih2⟩

private lemma clause3_hypPref (ϱ : ℕ) (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
    (colDepth : Fin (2 ^ ϱ) → ℕ) (val : Fin (2 ^ ϱ) → ℕ)
    (hlin : ∀ i₁ i₂ : Fin (2 ^ ϱ),
      (αPerm ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 = (αPerm i₁).1 ^^^ (αPerm i₂).1)
    (hdep : ∀ i, colDepth i ≤ ϱ)
    (hconst : ∀ i i', (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i) →
      colDepth i' = colDepth i)
    (i : Fin (2 ^ ϱ)) :
    (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val ϱ i).1 =
      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
          (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i') ∧
    (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val ϱ i).2 =
      (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
          (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i) ∧
          (αPerm i').1 < (αPerm i).1), val i') ∧
    ∀ k, k ≤ ϱ →
      (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k i).1 ≤
        (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
            (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i') ∧
      (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k i).2 ≤
        (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
            (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i') := by
  have hϱ := hypPrefIter_inv ϱ αPerm colDepth val hlin hdep hconst ϱ le_rfl i
  have hmin : min ϱ (ϱ - colDepth i) = ϱ - colDepth i := Nat.min_eq_right (Nat.sub_le ϱ _)
  rw [hmin] at hϱ
  refine ⟨hϱ.1, hϱ.2, fun k hk => ?_⟩
  have hinv := hypPrefIter_inv ϱ αPerm colDepth val hlin hdep hconst k hk i
  rw [hinv.1, hinv.2]
  have hsub : Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
      (αPerm i').1 >>> min k (ϱ - colDepth i) = (αPerm i).1 >>> min k (ϱ - colDepth i)) ⊆
      Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
      (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)) := by
    intro i' hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    have hle : min k (ϱ - colDepth i) ≤ ϱ - colDepth i := Nat.min_le_right _ _
    have hadd : min k (ϱ - colDepth i) + (ϱ - colDepth i - min k (ϱ - colDepth i)) = ϱ - colDepth i :=
      Nat.add_sub_of_le hle
    rw [← hadd, Nat.shiftRight_add, Nat.shiftRight_add, hi']
  have hsub2 : Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
      (αPerm i').1 >>> min k (ϱ - colDepth i) = (αPerm i).1 >>> min k (ϱ - colDepth i) ∧
      (αPerm i').1 < (αPerm i).1) ⊆
      Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
      (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)) :=
    Finset.Subset.trans (fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1) hsub
  exact ⟨Finset.sum_le_sum_of_subset hsub, Finset.sum_le_sum_of_subset hsub2⟩

/-! ## Section 4: Simultaneous Subtree-OR (`upOrIter`) & Shifted-Subinterval Invariance -/

private def upOrInit (μ ϱ s : ℕ) (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool)
    (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)) : Bool :=
  if hjs : j.1 + s ≤ ϱ then M ⟨j.1 + s, Nat.lt_succ_of_le hjs⟩ x else false

private def upOrStep (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θInv : Fin (2 ^ μ) → Fin (2 ^ μ))
    (k : ℕ) (u : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool)
    (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)) : Bool :=
  if hk : k < ϱ then
    if ϱ - (j.1 + s) ≤ k ∧ k < ϱ - j.1 then
      let sh : Fin (2 ^ μ) := θInv ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_of_lt_of_le hk hϱμ)⟩
      let x' : Fin (2 ^ μ) := ⟨x.1 ^^^ sh.1, Nat.xor_lt_two_pow x.2 sh.2⟩
      u j x || u j x'
    else u j x
  else u j x

private def upOrIter (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θInv : Fin (2 ^ μ) → Fin (2 ^ μ))
    (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool) : ℕ → Fin (ϱ + 1) → Fin (2 ^ μ) → Bool :=
  Nat.rec (upOrInit μ ϱ s M) (fun k prev => upOrStep μ ϱ s hϱμ θInv k prev)

private lemma xor_shift_subinterval_eq (p s τs q : ℕ) (hq : q < 2 ^ s) :
    ((p <<< s) ^^^ q) ^^^ τs = ((p ^^^ (τs >>> s)) <<< s) ^^^ (q ^^^ (τs % 2 ^ s)) := by
  apply Nat.eq_of_testBit_eq; intro m
  simp only [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases hm : m < s
  · have hge : ¬(s ≤ m) := Nat.not_le_of_lt hm
    simp [hm, hge]
  · have hge : s ≤ m := Nat.le_of_not_lt hm
    have hq0 : Nat.testBit q m = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by omega) hge))
    simp only [hm, decide_false, hge, decide_true, Bool.true_and, Bool.false_and,
      hq0, Bool.xor_false, Nat.testBit_shiftRight, Nat.add_sub_cancel' hge]

private lemma clause4a_xor_shift (f : ℕ → Bool) (p s τs : ℕ) :
    (∃ q, q < 2 ^ s ∧ f (((p <<< s) ^^^ q) ^^^ τs) = true) ↔
    (∃ q', q' < 2 ^ s ∧ f (((p ^^^ (τs >>> s)) <<< s) ^^^ q') = true) := by
  constructor
  · rintro ⟨q, hq, hf⟩
    refine ⟨q ^^^ (τs % 2 ^ s), Nat.xor_lt_two_pow hq (Nat.mod_lt _ (Nat.two_pow_pos s)), ?_⟩
    rwa [← xor_shift_subinterval_eq p s τs q hq]
  · rintro ⟨q', hq', hf⟩
    set q := q' ^^^ (τs % 2 ^ s)
    have hq : q < 2 ^ s := Nat.xor_lt_two_pow hq' (Nat.mod_lt _ (Nat.two_pow_pos s))
    refine ⟨q, hq, ?_⟩
    rw [xor_shift_subinterval_eq p s τs q hq]
    have hinv : q ^^^ (τs % 2 ^ s) = q' := by dsimp only [q]; rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    rwa [hinv]

private lemma upOrIter_false_of_gt {μ ϱ s : ℕ} (hϱμ : ϱ ≤ μ) (θInv : Fin (2 ^ μ) → Fin (2 ^ μ))
    (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool) (j : Fin (ϱ + 1)) (hgt : ¬(j.1 + s ≤ ϱ)) :
    ∀ k x, upOrIter μ ϱ s hϱμ θInv M k j x = false
  | 0, x => by change upOrInit μ ϱ s M j x = false; dsimp only [upOrInit]; rw [dif_neg hgt]
  | k + 1, x => by
    change upOrStep μ ϱ s hϱμ θInv k (upOrIter μ ϱ s hϱμ θInv M k) j x = false
    dsimp only [upOrStep]
    split_ifs <;> simp [upOrIter_false_of_gt hϱμ θInv M j hgt k]

private lemma upOrIter_inv (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θPerm : Equiv.Perm (Fin (2 ^ μ)))
    (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool)
    (hlin : ∀ x y : Fin (2 ^ μ),
      (θPerm ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩).1 = (θPerm x).1 ^^^ (θPerm y).1)
    (j : Fin (ϱ + 1)) (hjs : j.1 + s ≤ ϱ) :
    ∀ k, k ≤ ϱ → ∀ x : Fin (2 ^ μ),
      upOrIter μ ϱ s hϱμ (fun z => θPerm.symm z) M k j x = true ↔
        ∃ (r : ℕ) (_hr : r < 2 ^ min (k - (ϱ - (j.1 + s))) s) (x' : Fin (2 ^ μ)),
          (θPerm x').1 = (θPerm x).1 ^^^ (r <<< (ϱ - (j.1 + s))) ∧
          M ⟨j.1 + s, Nat.lt_succ_of_le hjs⟩ x' = true := by
  set lo := ϱ - (j.1 + s)
  set hi := ϱ - j.1
  have hhi : hi = lo + s := by omega
  intro k
  induction k with
  | zero =>
    intro _ x
    have hm0 : min (0 - lo) s = 0 := by simp
    change upOrInit μ ϱ s M j x = true ↔ _
    dsimp only [upOrInit]
    rw [dif_pos hjs, hm0, pow_zero]
    constructor
    · intro hM; exact ⟨0, by omega, x, by simp, hM⟩
    · rintro ⟨r, hr, x', hx', hM⟩
      have hr0 : r = 0 := by omega
      subst hr0; simp only [Nat.zero_shiftLeft, Nat.xor_zero] at hx'
      have hxx : x' = x := θPerm.injective (Fin.ext hx')
      rwa [hxx] at hM
  | succ k ih =>
    intro hk1 x
    have hk : k < ϱ := by omega
    change upOrStep μ ϱ s hϱμ (fun z => θPerm.symm z) k (upOrIter μ ϱ s hϱμ (fun z => θPerm.symm z) M k) j x = true ↔ _
    dsimp only [upOrStep]
    rw [dif_pos hk]
    by_cases hrange : lo ≤ k ∧ k < hi
    · rw [if_pos hrange, Bool.or_eq_true]
      set sh : Fin (2 ^ μ) := θPerm.symm ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_of_lt_of_le hk hϱμ)⟩
      set xSib : Fin (2 ^ μ) := ⟨x.1 ^^^ sh.1, Nat.xor_lt_two_pow x.2 sh.2⟩
      have hθSib : (θPerm xSib).1 = (θPerm x).1 ^^^ 2 ^ k := by
        rw [hlin x sh]
        have hs : θPerm sh = ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_of_lt_of_le hk hϱμ)⟩ :=
          θPerm.apply_symm_apply _
        rw [hs]
      rw [ih (by omega) x, ih (by omega) xSib]
      have hm1 : min (k - lo) s = k - lo := Nat.min_eq_left (by omega)
      have hm2 : min (k + 1 - lo) s = k - lo + 1 := by omega
      rw [hm1, hm2]
      set d := k - lo
      have hkEq : lo + d = k := by omega
      constructor
      · rintro (⟨r, hr, x', hx', hM⟩ | ⟨r, hr, x', hx', hM⟩)
        · refine ⟨r, lt_trans hr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self d)), x', hx', hM⟩
        · refine ⟨r + 2 ^ d, by rw [pow_succ]; omega, x', ?_, hM⟩
          rw [hx', hθSib, Nat.xor_assoc]
          congr 1
          have hsh : (r + 2 ^ d) <<< lo = 2 ^ k ^^^ (r <<< lo) := by
            apply Nat.eq_of_testBit_eq; intro t
            rw [Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_shiftLeft]
            by_cases ht : lo ≤ t
            · simp only [ht, decide_true, Bool.true_and]
              by_cases htk : t = k
              · have hsub : t - lo = d := by omega
                rw [hsub, htk, Nat.testBit_two_pow_self, Nat.testBit_lt_two_pow hr, Bool.xor_false]
                rw [Nat.testBit_eq_decide_div_mod_eq,
                    Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hr]; simp
              · rw [Nat.testBit_two_pow_of_ne (Ne.symm htk), Bool.false_xor]
                by_cases hlt : t - lo < d
                · have h1 : 2 ^ (t - lo + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 hlt
                  rcases h1 with ⟨c', hc'⟩
                  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                      hc', pow_succ,
                      show 2 ^ (t - lo) * 2 * c' = (2 * c') * 2 ^ (t - lo) by ring,
                      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
                  simp [Nat.add_mod]
                · have hgt : d < t - lo := by omega
                  have hlt_tot : r + 2 ^ d < 2 ^ (t - lo) := by
                    calc r + 2 ^ d < 2 ^ d + 2 ^ d := by omega
                      _ = 2 ^ (d + 1) := by rw [pow_succ]; ring
                      _ ≤ 2 ^ (t - lo) := Nat.pow_le_pow_right (by omega) hgt
                  rw [Nat.testBit_lt_two_pow hlt_tot, Nat.testBit_lt_two_pow (lt_trans hr (Nat.pow_lt_pow_right (by omega) hgt))]
            · simp only [ht, decide_false, Bool.false_and, Bool.xor_false]
              exact (Nat.testBit_two_pow_of_ne (by omega : k ≠ t)).symm
          exact hsh.symm
      · rintro ⟨r, hr, x', hx', hM⟩
        by_cases hlt : r < 2 ^ d
        · exact Or.inl ⟨r, hlt, x', hx', hM⟩
        · refine Or.inr ⟨r - 2 ^ d, by rw [pow_succ] at hr; omega, x', ?_, hM⟩
          rw [hx', hθSib, Nat.xor_assoc]
          congr 1
          have hge : 2 ^ d ≤ r := Nat.le_of_not_lt hlt
          have hr' : r - 2 ^ d < 2 ^ d := by rw [pow_succ] at hr; omega
          have hsh : r <<< lo = 2 ^ k ^^^ ((r - 2 ^ d) <<< lo) := by
            have hadd : r = (r - 2 ^ d) + 2 ^ d := (Nat.sub_add_cancel hge).symm
            conv_lhs => rw [hadd]
            apply Nat.eq_of_testBit_eq; intro t
            rw [Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_shiftLeft]
            by_cases ht : lo ≤ t
            · simp only [ht, decide_true, Bool.true_and]
              by_cases htk : t = k
              · have hsub : t - lo = d := by omega
                rw [hsub, htk, Nat.testBit_two_pow_self, Nat.testBit_lt_two_pow hr', Bool.xor_false]
                rw [Nat.testBit_eq_decide_div_mod_eq,
                    Nat.add_div_right _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hr']; simp
              · rw [Nat.testBit_two_pow_of_ne (Ne.symm htk), Bool.false_xor]
                by_cases hlt' : t - lo < d
                · have h1 : 2 ^ (t - lo + 1) ∣ 2 ^ d := Nat.pow_dvd_pow 2 hlt'
                  rcases h1 with ⟨c', hc'⟩
                  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
                      hc', pow_succ,
                      show 2 ^ (t - lo) * 2 * c' = (2 * c') * 2 ^ (t - lo) by ring,
                      Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
                  simp [Nat.add_mod]
                · have hgt : d < t - lo := by omega
                  have hlt_tot : (r - 2 ^ d) + 2 ^ d < 2 ^ (t - lo) := by
                    calc (r - 2 ^ d) + 2 ^ d < 2 ^ d + 2 ^ d := by omega
                      _ = 2 ^ (d + 1) := by rw [pow_succ]; ring
                      _ ≤ 2 ^ (t - lo) := Nat.pow_le_pow_right (by omega) hgt
                  rw [Nat.testBit_lt_two_pow hlt_tot, Nat.testBit_lt_two_pow (lt_trans hr' (Nat.pow_lt_pow_right (by omega) hgt))]
            · simp only [ht, decide_false, Bool.false_and, Bool.xor_false]
              exact (Nat.testBit_two_pow_of_ne (by omega : k ≠ t)).symm
          exact hsh
    · rw [if_neg hrange]
      have hmEq : min (k + 1 - lo) s = min (k - lo) s := by omega
      rw [hmEq]; exact ih (by omega) x

private lemma clause4b_upOrIter (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θPerm : Equiv.Perm (Fin (2 ^ μ)))
    (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool)
    (hlin : ∀ x y : Fin (2 ^ μ),
      (θPerm ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩).1 = (θPerm x).1 ^^^ (θPerm y).1)
    (hMconst : ∀ (j : Fin (ϱ + 1)) (x y : Fin (2 ^ μ)),
      (θPerm x).1 >>> (ϱ - j.1) = (θPerm y).1 >>> (ϱ - j.1) → M j x = M j y)
    (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)) :
    upOrIter μ ϱ s hϱμ (fun z => θPerm.symm z) M ϱ j x = true ↔
      ∃ (hjs : j.1 + s ≤ ϱ) (q : ℕ), q < 2 ^ s ∧
        ∃ x' : Fin (2 ^ μ),
          (θPerm x').1 >>> (ϱ - (j.1 + s)) =
            (((θPerm x).1 >>> (ϱ - j.1)) <<< s) ^^^ q ∧
          M ⟨j.1 + s, Nat.lt_succ_of_le hjs⟩ x' = true := by
  by_cases hjs : j.1 + s ≤ ϱ
  · have hinv := upOrIter_inv μ ϱ s hϱμ θPerm M hlin j hjs ϱ le_rfl x
    have hm : min (ϱ - (ϱ - (j.1 + s))) s = s := Nat.min_eq_right (by omega)
    rw [hm] at hinv; rw [hinv]
    set lo := ϱ - (j.1 + s)
    set hi := ϱ - j.1
    have hhi : hi = lo + s := by omega
    constructor
    · rintro ⟨r, hr, x', hx', hM⟩
      set mid := ((θPerm x).1 >>> lo) % 2 ^ s
      set q := mid ^^^ r
      have hq : q < 2 ^ s := Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos s)) hr
      refine ⟨hjs, q, hq, x', ?_, hM⟩
      rw [hx']
      apply Nat.eq_of_testBit_eq; intro t
      rw [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_shiftLeft]
      by_cases ht : t < s
      · have hge : ¬(s ≤ t) := Nat.not_le_of_lt ht
        simp only [hge, decide_false, Bool.false_and, Bool.false_xor]
        have hlo : lo ≤ lo + t := Nat.le_add_right lo t
        simp only [hlo, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
        dsimp only [q, mid]
        simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, ht, Nat.testBit_shiftRight]
      · have hge : s ≤ t := Nat.le_of_not_lt ht
        have hlo : lo ≤ lo + t := Nat.le_add_right lo t
        have hr0 : Nat.testBit r t = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hge))
        have hq0 : Nat.testBit q t = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by omega) hge))
        simp only [hge, hlo, decide_true, Bool.true_and, Nat.add_sub_cancel_left, hr0, hq0,
          Bool.xor_false, Nat.testBit_shiftRight]
        congr 1; omega
    · rintro ⟨_, q, hq, x', hx', hM⟩
      set mid := ((θPerm x).1 >>> lo) % 2 ^ s
      set r := mid ^^^ q
      have hr : r < 2 ^ s := Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos s)) hq
      have hlt_pow : (θPerm x).1 ^^^ (r <<< lo) < 2 ^ μ := by
        refine Nat.xor_lt_two_pow (θPerm x).2 ?_
        rw [Nat.shiftLeft_eq]
        calc r * 2 ^ lo < 2 ^ s * 2 ^ lo := Nat.mul_lt_mul_of_pos_right hr (Nat.two_pow_pos lo)
          _ = 2 ^ (s + lo) := (pow_add 2 s lo).symm
          _ ≤ 2 ^ μ := Nat.pow_le_pow_right (by omega) (by omega)
      set y' : Fin (2 ^ μ) := θPerm.symm ⟨(θPerm x).1 ^^^ (r <<< lo), hlt_pow⟩
      have hθy' : (θPerm y').1 = (θPerm x).1 ^^^ (r <<< lo) := congrArg Fin.val (θPerm.apply_symm_apply _)
      have hshr_eq : (θPerm y').1 >>> lo = (θPerm x').1 >>> lo := by
        rw [hx', hθy']
        apply Nat.eq_of_testBit_eq; intro t
        simp only [Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_shiftLeft]
        by_cases ht : t < s
        · have hge : ¬(s ≤ t) := Nat.not_le_of_lt ht
          have hlo : lo ≤ lo + t := Nat.le_add_right lo t
          simp only [hge, decide_false, Bool.false_and, Bool.false_xor, hlo, decide_true, Bool.true_and,
            Nat.add_sub_cancel_left]
          dsimp only [r, mid]
          simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, ht, Nat.testBit_shiftRight]
        · have hge : s ≤ t := Nat.le_of_not_lt ht
          have hlo : lo ≤ lo + t := Nat.le_add_right lo t
          have hr0 : Nat.testBit r t = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) hge))
          have hq0 : Nat.testBit q t = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by omega) hge))
          simp only [hge, hlo, decide_true, Bool.true_and, Nat.add_sub_cancel_left, hr0, hq0,
            Bool.xor_false]
          congr 1; omega
      refine ⟨r, hr, y', hθy', ?_⟩
      rw [hMconst ⟨j.1 + s, Nat.lt_succ_of_le hjs⟩ y' x' hshr_eq]; exact hM
  · rw [upOrIter_false_of_gt hϱμ _ M j hjs ϱ x]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro h; exact absurd h hjs

/-! ## Section 5: Unique-Fixpoint Verification (`baseExp` & Well-Founded Marking) -/

private def baseExpStep (H E : ℕ) (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
    (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
  let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
    (fun e => eCur (dst e) + stepOf e / 2)
  (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
    (fun e => eCur (src e) + stepOf e / 2)

private lemma fold_min_le_init {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ) :
    s.fold min init f ≤ init := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans (min_le_right _ _) ih

private lemma fold_min_le_mem {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ) {a : α} (ha : a ∈ s) :
    s.fold min init f ≤ f a := by
  induction s using Finset.induction_on with
  | empty => exact absurd ha (Finset.notMem_empty a)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hmem)

private lemma le_fold_min {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ) (c : ℕ)
    (hinit : c ≤ init) (hmem : ∀ a ∈ s, c ≤ f a) :
    c ≤ s.fold min init f := by
  induction s using Finset.induction_on with
  | empty => simpa using hinit
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    exact le_min (hmem b (Finset.mem_insert_self b s))
      (ih (fun a ha => hmem a (Finset.mem_insert_of_mem ha)))

private lemma fold_min_eq_init_or_mem {α : Type*} (s : Finset α) (init : ℕ) (f : α → ℕ) :
    s.fold min init f = init ∨ ∃ a ∈ s, s.fold min init f = f a := by
  induction s using Finset.induction_on with
  | empty => left; simp
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases min_choice (f b) (s.fold min init f) with h1 | h2
    · right; exact ⟨b, Finset.mem_insert_self b s, h1⟩
    · rw [h2]; rcases ih with h | ⟨a, ha, hfa⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, Finset.mem_insert_of_mem ha, hfa⟩

private lemma clause5a_baseExp_unique (H E ϱ fExp : ℕ)
    (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ) (eInit f : Fin H → ℕ)
    (hstep : ∀ e, 1 ≤ stepOf e / 2)
    (hinit : ∀ v, fExp ≤ eInit v ∧ eInit v ≤ ϱ)
    (hfix : ∀ v, f v =
      (Finset.univ.filter fun e : Fin E => dst e = v).fold min
        ((Finset.univ.filter fun e : Fin E => src e = v).fold min (eInit v)
          (fun e => f (dst e) + stepOf e / 2))
        (fun e => f (src e) + stepOf e / 2)) :
    f = Nat.iterate (baseExpStep H E src dst stepOf) (ϱ + 1) eInit := by
  let g (k : ℕ) : Fin H → ℕ := Nat.iterate (baseExpStep H E src dst stepOf) k eInit
  have hg_succ : ∀ k, g (k + 1) = baseExpStep H E src dst stepOf (g k) := fun k =>
    Function.iterate_succ_apply' (baseExpStep H E src dst stepOf) k eInit
  have hf_le_init : ∀ v, f v ≤ eInit v := fun v => by
    rw [hfix v]
    exact le_trans (fold_min_le_init _ _ _) (fold_min_le_init _ _ _)
  have hf_le_src : ∀ e, f (src e) ≤ f (dst e) + stepOf e / 2 := fun e => by
    rw [hfix (src e)]
    exact le_trans (fold_min_le_init _ _ _)
      (fold_min_le_mem _ _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩))
  have hf_le_dst : ∀ e, f (dst e) ≤ f (src e) + stepOf e / 2 := fun e => by
    rw [hfix (dst e)]
    exact fold_min_le_mem _ _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩)
  have hfg : ∀ k v, f v ≤ g k v := by
    intro k; induction k with
    | zero => exact hf_le_init
    | succ k ih =>
      intro v; rw [hg_succ k]; dsimp only [baseExpStep]
      refine le_fold_min _ _ _ _ (le_fold_min _ _ _ _ (ih v) fun e he => ?_) fun e he => ?_
      · have hs : src e = v := (Finset.mem_filter.mp he).2
        rw [← hs]; exact le_trans (hf_le_src e) (Nat.add_le_add_right (ih (dst e)) _)
      · have hd : dst e = v := (Finset.mem_filter.mp he).2
        rw [← hd]; exact le_trans (hf_le_dst e) (Nat.add_le_add_right (ih (src e)) _)
  have hgf_mono : ∀ k v, g (k + 1) v ≤ g k v := fun k v => by
    rw [hg_succ k]; dsimp only [baseExpStep]
    exact le_trans (fold_min_le_init _ _ _) (fold_min_le_init _ _ _)
  have hg_le_init : ∀ k v, g k v ≤ eInit v := by
    intro k; induction k with
    | zero => intro v; exact le_rfl
    | succ k ih => intro v; exact le_trans (hgf_mono k v) (ih v)
  have hgf : ∀ k v, f v ≤ k → g k v ≤ f v := by
    intro k; induction k with
    | zero =>
      intro v hfv
      have hf0 : f v = 0 := by omega
      have hch := fold_min_eq_init_or_mem (Finset.univ.filter fun e : Fin E => dst e = v)
        ((Finset.univ.filter fun e : Fin E => src e = v).fold min (eInit v)
          (fun e => f (dst e) + stepOf e / 2))
        (fun e => f (src e) + stepOf e / 2)
      rw [← hfix v, hf0] at hch
      rcases hch with hs1 | ⟨e, _, heq⟩
      · have hch2 := fold_min_eq_init_or_mem (Finset.univ.filter fun e : Fin E => src e = v)
          (eInit v) (fun e => f (dst e) + stepOf e / 2)
        rw [← hs1] at hch2
        rcases hch2 with he | ⟨e, _, heq⟩
        · change eInit v ≤ f v; omega
        · have := hstep e; omega
      · have := hstep e; omega
    | succ k ih =>
      intro v hfv
      have hch := fold_min_eq_init_or_mem (Finset.univ.filter fun e : Fin E => dst e = v)
        ((Finset.univ.filter fun e : Fin E => src e = v).fold min (eInit v)
          (fun e => f (dst e) + stepOf e / 2))
        (fun e => f (src e) + stepOf e / 2)
      rw [← hfix v] at hch
      rcases hch with hs1 | ⟨e, he, heq⟩
      · have hch2 := fold_min_eq_init_or_mem (Finset.univ.filter fun e : Fin E => src e = v)
          (eInit v) (fun e => f (dst e) + stepOf e / 2)
        rw [← hs1] at hch2
        rcases hch2 with heInit | ⟨e, he, heq⟩
        · rw [heInit]; exact hg_le_init (k + 1) v
        · have hw := hstep e
          have hsub : f (dst e) ≤ k := by omega
          have hle1 : g (k + 1) v ≤ g k (dst e) + stepOf e / 2 := by
            rw [hg_succ k]; dsimp only [baseExpStep]
            exact le_trans (fold_min_le_init _ _ _) (fold_min_le_mem _ _ _ he)
          have hle2 := ih (dst e) hsub
          omega
      · have hw := hstep e
        have hsub : f (src e) ≤ k := by omega
        have hle1 : g (k + 1) v ≤ g k (src e) + stepOf e / 2 := by
          rw [hg_succ k]; dsimp only [baseExpStep]
          exact fold_min_le_mem _ _ _ he
        have hle2 := ih (src e) hsub
        omega
  funext v
  have hle : f v ≤ ϱ + 1 := le_trans (hf_le_init v) (le_trans (hinit v).2 (Nat.le_succ ϱ))
  exact le_antisymm (hfg (ϱ + 1) v) (hgf (ϱ + 1) v hle)

private lemma clause5b_mark_unique (α : Type) (ϱ : ℕ)
    (rhs : (Fin (ϱ + 1) → α → ℕ → Bool) → Fin (ϱ + 1) → α → ℕ → Bool)
    (M₁ M₂ : Fin (ϱ + 1) → α → ℕ → Bool)
    (hdep : ∀ (A B : Fin (ϱ + 1) → α → ℕ → Bool) (j : Fin (ϱ + 1)) (v : α) (p : ℕ),
      (∀ (j' : Fin (ϱ + 1)), j.1 < j'.1 → ∀ v' p', A j' v' p' = B j' v' p') →
      rhs A j v p = rhs B j v p)
    (h1 : ∀ j v p, M₁ j v p = rhs M₁ j v p)
    (h2 : ∀ j v p, M₂ j v p = rhs M₂ j v p) :
    M₁ = M₂ := by
  have hind : ∀ d (j : Fin (ϱ + 1)), ϱ - j.1 ≤ d → ∀ v p, M₁ j v p = M₂ j v p := by
    intro d; induction d with
    | zero =>
      intro j hj v p
      rw [h1 j v p, h2 j v p]
      exact hdep M₁ M₂ j v p (fun j' hj' => absurd hj' (by omega))
    | succ d ih =>
      intro j hj v p
      rw [h1 j v p, h2 j v p]
      exact hdep M₁ M₂ j v p (fun j' hj' v' p' => ih j' (by omega) v' p')
  funext j v p
  exact hind ϱ j (Nat.sub_le ϱ j.1) v p

end HalvingLocalGrid
end SimpleOmega94

/-! ## Top-Level `theorem solution` Matching `SimpleOmega94.halving_local_grid` -/

open SimpleOmega94 in
open SimpleOmega94.HalvingLocalGrid in
theorem solution :
    -- (1) `P`-bit ceiling-rounded hypercube average
    let approxAvgStep {μ : ℕ} (k : ℕ) (f : (Fin μ → Bool) → ℕ) : (Fin μ → Bool) → ℕ :=
      fun x =>
        if _hk : k < μ then
          let x' : Fin μ → Bool := fun j => if j.1 = k then !x j else x j
          (f x + f x' + 1) / 2
        else f x
    let approxAvgIter {μ : ℕ} (P : ℕ) (f : (Fin μ → Bool) → ℕ) : ℕ → (Fin μ → Bool) → ℕ :=
      Nat.rec (fun x => f x * 2 ^ P) (fun k prev => approxAvgStep k prev)
    let approxAvgP {μ : ℕ} (P : ℕ) (f : (Fin μ → Bool) → ℕ) : ℕ :=
      approxAvgIter P f μ (fun _ => false)
    -- (2) Midpoint colony bijection `yMid`
    let yMid (ϱ j p : ℕ) : ℕ := (2 * p + 1) * 2 ^ (ϱ - 1 - j)
    let ctzUp (ϱ y : ℕ) : ℕ := ((List.range ϱ).find? (fun k => Nat.testBit y k)).getD 0
    let jOfYMid (ϱ y : ℕ) : ℕ := ϱ - 1 - ctzUp ϱ y
    let pOfYMid (ϱ y : ℕ) : ℕ := (y >>> ctzUp ϱ y) / 2
    -- (3) Hypercube parallel prefix & colony sum (`hypPrefIter`)
    let hypPrefStep (ϱ : ℕ) (αPerm αInv : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (colDepth : Fin (2 ^ ϱ) → ℕ) (k : ℕ)
        (st : Fin (2 ^ ϱ) → ℕ × ℕ) (i : Fin (2 ^ ϱ)) : ℕ × ℕ :=
      if hk : k < ϱ then
        if k < ϱ - colDepth i then
          let s : Fin (2 ^ ϱ) := αInv ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two hk⟩
          let i' : Fin (2 ^ ϱ) := ⟨i.1 ^^^ s.1, Nat.xor_lt_two_pow i.2 s.2⟩
          let cur := st i
          let sib := st i'
          (cur.1 + sib.1, if Nat.testBit (αPerm i).1 k then cur.2 + sib.1 else cur.2)
        else st i
      else st i
    let hypPrefIter (ϱ : ℕ) (αPerm αInv : Fin (2 ^ ϱ) → Fin (2 ^ ϱ))
        (colDepth : Fin (2 ^ ϱ) → ℕ) (val : Fin (2 ^ ϱ) → ℕ) : ℕ → Fin (2 ^ ϱ) → ℕ × ℕ :=
      Nat.rec (fun i => (val i, 0)) (fun k prev => hypPrefStep ϱ αPerm αInv colDepth k prev)
    -- (4) Hypercube simultaneous subtree-OR (`upOrIter`) for ALL `j ∈ 0..ϱ`
    let upOrInit (μ ϱ s : ℕ) (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool)
        (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)) : Bool :=
      if hjs : j.1 + s ≤ ϱ then M ⟨j.1 + s, Nat.lt_succ_of_le hjs⟩ x else false
    let upOrStep (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θInv : Fin (2 ^ μ) → Fin (2 ^ μ))
        (k : ℕ) (u : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool)
        (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)) : Bool :=
      if hk : k < ϱ then
        if ϱ - (j.1 + s) ≤ k ∧ k < ϱ - j.1 then
          let sh : Fin (2 ^ μ) := θInv ⟨2 ^ k, Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_of_lt_of_le hk hϱμ)⟩
          let x' : Fin (2 ^ μ) := ⟨x.1 ^^^ sh.1, Nat.xor_lt_two_pow x.2 sh.2⟩
          u j x || u j x'
        else u j x
      else u j x
    let upOrIter (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θInv : Fin (2 ^ μ) → Fin (2 ^ μ))
        (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool) : ℕ → Fin (ϱ + 1) → Fin (2 ^ μ) → Bool :=
      Nat.rec (upOrInit μ ϱ s M) (fun k prev => upOrStep μ ϱ s hϱμ θInv k prev)
    -- (5) Bellman-Ford `baseExpStep`
    let baseExpStep (H E : ℕ) (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
        (eCur : Fin H → ℕ) (v : Fin H) : ℕ :=
      let s1 := (Finset.univ.filter fun e : Fin E => src e = v).fold min (eCur v)
        (fun e => eCur (dst e) + stepOf e / 2)
      (Finset.univ.filter fun e : Fin E => dst e = v).fold min s1
        (fun e => eCur (src e) + stepOf e / 2)
    -- Clause (1): `approxAvgP` properties
    (∀ (μ P M : ℕ) (f : (Fin μ → Bool) → ℕ),
      (∀ x, f x ≤ M) →
      (∀ k x, approxAvgIter P f k x ≤ M * 2 ^ P) ∧
      (∀ x, approxAvgIter P f μ x = approxAvgP P f) ∧
      (∑ x : Fin μ → Bool, f x) * 2 ^ P ≤ 2 ^ μ * approxAvgP P f ∧
      2 * (2 ^ μ * approxAvgP P f) ≤ 2 * ((∑ x : Fin μ → Bool, f x) * 2 ^ P) + μ * 2 ^ μ) ∧
    -- Clause (2): `yMid` bijection & containment properties
    (∀ (ϱ : ℕ), 1 ≤ ϱ →
      (∀ j p, j < ϱ → p < 2 ^ j →
        1 ≤ yMid ϱ j p ∧ yMid ϱ j p < 2 ^ ϱ ∧
        yMid ϱ j p >>> (ϱ - j) = p ∧
        jOfYMid ϱ (yMid ϱ j p) = j ∧ pOfYMid ϱ (yMid ϱ j p) = p) ∧
      (∀ y, 1 ≤ y → y < 2 ^ ϱ →
        jOfYMid ϱ y < ϱ ∧ pOfYMid ϱ y < 2 ^ (jOfYMid ϱ y) ∧
        yMid ϱ (jOfYMid ϱ y) (pOfYMid ϱ y) = y)) ∧
    -- Clause (3): `hypPrefIter` exact colony sum & prefix sum
    (∀ (ϱ : ℕ) (αPerm : Equiv.Perm (Fin (2 ^ ϱ)))
      (colDepth : Fin (2 ^ ϱ) → ℕ) (val : Fin (2 ^ ϱ) → ℕ),
      (∀ i₁ i₂ : Fin (2 ^ ϱ),
        (αPerm ⟨i₁.1 ^^^ i₂.1, Nat.xor_lt_two_pow i₁.2 i₂.2⟩).1 = (αPerm i₁).1 ^^^ (αPerm i₂).1) →
      (∀ i, colDepth i ≤ ϱ) →
      (∀ i i', (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i) →
        colDepth i' = colDepth i) →
      ∀ (i : Fin (2 ^ ϱ)),
        (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val ϱ i).1 =
          (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
              (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i') ∧
        (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val ϱ i).2 =
          (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
              (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i) ∧
              (αPerm i').1 < (αPerm i).1), val i') ∧
        ∀ k, k ≤ ϱ →
          (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k i).1 ≤
            (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
                (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i') ∧
          (hypPrefIter ϱ (fun x => αPerm x) (fun x => αPerm.symm x) colDepth val k i).2 ≤
            (∑ i' ∈ Finset.univ.filter (fun i' : Fin (2 ^ ϱ) =>
                (αPerm i').1 >>> (ϱ - colDepth i) = (αPerm i).1 >>> (ϱ - colDepth i)), val i')) ∧
    -- Clause (4): `upOrIter` exact subtree-OR & shifted-subinterval invariance
    ((∀ (f : ℕ → Bool) (p s τs : ℕ),
        (∃ q, q < 2 ^ s ∧ f (((p <<< s) ^^^ q) ^^^ τs) = true) ↔
        (∃ q', q' < 2 ^ s ∧ f (((p ^^^ (τs >>> s)) <<< s) ^^^ q') = true)) ∧
     (∀ (μ ϱ s : ℕ) (hϱμ : ϱ ≤ μ) (θPerm : Equiv.Perm (Fin (2 ^ μ)))
        (M : Fin (ϱ + 1) → Fin (2 ^ μ) → Bool),
        (∀ x y : Fin (2 ^ μ),
          (θPerm ⟨x.1 ^^^ y.1, Nat.xor_lt_two_pow x.2 y.2⟩).1 = (θPerm x).1 ^^^ (θPerm y).1) →
        (∀ (j : Fin (ϱ + 1)) (x y : Fin (2 ^ μ)),
          (θPerm x).1 >>> (ϱ - j.1) = (θPerm y).1 >>> (ϱ - j.1) → M j x = M j y) →
        ∀ (j : Fin (ϱ + 1)) (x : Fin (2 ^ μ)),
          upOrIter μ ϱ s hϱμ (fun z => θPerm.symm z) M ϱ j x = true ↔
            ∃ (hjs : j.1 + s ≤ ϱ) (q : ℕ), q < 2 ^ s ∧
              ∃ x' : Fin (2 ^ μ),
                (θPerm x').1 >>> (ϱ - (j.1 + s)) =
                  (((θPerm x).1 >>> (ϱ - j.1)) <<< s) ^^^ q ∧
                M ⟨j.1 + s, Nat.lt_succ_of_le hjs⟩ x' = true)) ∧
    -- Clause (5): Unique-fixpoint verification for `baseExp`, `colMark`, and `baseMark`
    ((∀ (H E ϱ fExp : ℕ) (src dst : Fin E → Fin H) (stepOf : Fin E → ℕ)
        (eInit f : Fin H → ℕ),
        (∀ e, 1 ≤ stepOf e / 2) →
        (∀ v, fExp ≤ eInit v ∧ eInit v ≤ ϱ) →
        (∀ v, f v =
          (Finset.univ.filter fun e : Fin E => dst e = v).fold min
            ((Finset.univ.filter fun e : Fin E => src e = v).fold min (eInit v)
              (fun e => f (dst e) + stepOf e / 2))
            (fun e => f (src e) + stepOf e / 2)) →
        f = Nat.iterate (baseExpStep H E src dst stepOf) (ϱ + 1) eInit) ∧
     (∀ (α : Type) (ϱ : ℕ) (rhs : (Fin (ϱ + 1) → α → ℕ → Bool) → Fin (ϱ + 1) → α → ℕ → Bool)
        (M₁ M₂ : Fin (ϱ + 1) → α → ℕ → Bool),
        (∀ (A B : Fin (ϱ + 1) → α → ℕ → Bool) (j : Fin (ϱ + 1)) (v : α) (p : ℕ),
          (∀ (j' : Fin (ϱ + 1)), j.1 < j'.1 → ∀ v' p', A j' v' p' = B j' v' p') →
          rhs A j v p = rhs B j v p) →
        (∀ j v p, M₁ j v p = rhs M₁ j v p) →
        (∀ j v p, M₂ j v p = rhs M₂ j v p) →
        M₁ = M₂)) :=
  ⟨clause1_approxAvgP, clause2_yMid, clause3_hypPref, ⟨clause4a_xor_shift, clause4b_upOrIter⟩,
   ⟨clause5a_baseExp_unique, clause5b_mark_unique⟩⟩
