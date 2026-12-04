-- Prove2me | solution 1 for DynStrings.Supplement.bounded_wordram_gap_distribution
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T21:29:01.489969+00:00
-- url     : https://prove2.me/submissions/19704416-3c3c-4c6e-b222-0745ee20b9ce

import Mathlib

open scoped BigOperators


/-- A bounded draw produces a uniform accepted gap or one distinguished
failure outcome. Each gap has the same number of preimages. -/
private theorem bounded_gap_fiber (M k : ℕ) (hk : 0 < k) (g : Fin k) :
    ((Finset.univ : Finset (Fin M)).filter
      fun u => u.val < (M / k) * k ∧ u.val % k = g.val).card = M / k := by
  classical
  have hcard : (Finset.univ : Finset (Fin (M / k))).card = M / k := by simp
  apply Eq.trans ?_ hcard
  symm
  have hcut : M / k * k ≤ M := Nat.div_mul_le_self M k
  refine Finset.card_bij (fun q _ => ⟨q.val * k + g.val, ?_⟩) ?_ ?_ ?_
  · exact ((Nat.add_lt_add_left g.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ q.isLt)).trans_le hcut
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact (Nat.add_lt_add_left g.isLt _).trans_le
        (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ q.isLt)
    · simp [Nat.mul_comm q.val k, Nat.mod_eq_of_lt g.isLt]
  · intro q _ p _ h
    apply Fin.ext
    have hh := congrArg Fin.val h
    exact Nat.eq_of_mul_eq_mul_right hk (Nat.add_right_cancel hh)
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    refine ⟨⟨u.val / k, (Nat.div_lt_iff_lt_mul hk).2 h.1⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    change u.val / k * k + g.val = u.val
    rw [← h.2, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

/-- The distinguished outcome has exactly the remainder number of preimages. -/
private theorem bounded_gap_failure_count (M k : ℕ) :
    ((Finset.univ : Finset (Fin M)).filter fun u => M / k * k ≤ u.val).card = M % k := by
  classical
  have hcut : M / k * k ≤ M := Nat.div_mul_le_self M k
  have heap : M / k * k + M % k = M := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.mod_add_div]
  have hcard : (Finset.univ : Finset (Fin (M % k))).card = M % k := by simp
  apply Eq.trans ?_ hcard
  symm
  refine Finset.card_bij (fun q _ => ⟨M / k * k + q.val, by omega⟩) ?_ ?_ ?_
  · intro q _
    simp
  · intro q _ p _ h
    apply Fin.ext
    have hh := congrArg Fin.val h
    exact Nat.add_left_cancel hh
  · intro u hu
    have h := (Finset.mem_filter.mp hu).2
    refine ⟨⟨u.val - M / k * k, by omega⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    exact Nat.add_sub_of_le h

/-- An atom of the full order can cost a factor of at most one live-set size
per current exceptional entry. Uniformity is only required for the
nonexceptional suborder. The status probability bound may come from
history-dependent Bernoulli draws. -/
private theorem exceptional_gap_atom_bound {α : Type*} [DecidableEq α]
    (S : Finset α) (ε : ℝ) (hε : 0 ≤ ε) (mass : Finset α → ℝ)
    (h : ∀ B ∈ S.powerset, mass B ≤ ε ^ B.card / ((S.card - B.card).factorial : ℝ)) :
    (∑ B ∈ S.powerset, mass B) ≤
      Real.exp ((S.card : ℝ) ^ 2 * ε) / (S.card.factorial : ℝ) := by
  let n := S.card
  have hfac (a : ℕ) : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  apply (le_div_iff₀ (hfac n)).2
  rw [Finset.sum_mul]
  have hpoint (B : Finset α) (hB : B ∈ S.powerset) :
      mass B * (n.factorial : ℝ) ≤ ((n : ℝ) * ε) ^ B.card := by
    obtain hk : B.card ≤ n := Finset.card_le_card (Finset.mem_powerset.mp hB)
    have hfactor : (n.factorial : ℝ) =
        ((n - B.card).factorial : ℝ) * (n.descFactorial B.card : ℝ) := by
      exact_mod_cast (Nat.factorial_mul_descFactorial hk).symm
    have hdesc : (n.descFactorial B.card : ℝ) ≤ (n : ℝ) ^ B.card := by
      exact_mod_cast Nat.descFactorial_le_pow n B.card
    calc
      _ ≤ (ε ^ B.card / ((n - B.card).factorial : ℝ)) * (n.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (h B hB) (hfac n).le
      _ = ε ^ B.card * (n.descFactorial B.card : ℝ) := by
        rw [hfactor]
        field_simp
      _ ≤ ε ^ B.card * (n : ℝ) ^ B.card := mul_le_mul_of_nonneg_left hdesc (pow_nonneg hε _)
      _ = _ := by rw [mul_pow, mul_comm]
  have hsum : (∑ B ∈ S.powerset, ((n : ℝ) * ε) ^ B.card) =
      (1 + (n : ℝ) * ε) ^ n := by
    simpa [Finset.prod_const] using
      (Finset.prod_one_add (f := fun _ : α => (n : ℝ) * ε) S).symm
  calc
    _ ≤ ∑ B ∈ S.powerset, ((n : ℝ) * ε) ^ B.card := Finset.sum_le_sum hpoint
    _ = (1 + (n : ℝ) * ε) ^ n := hsum
    _ ≤ (Real.exp ((n : ℝ) * ε)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((n : ℝ) * ε)]) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; dsimp [n]; ring

private theorem round_count_le {w : ℕ} (hw : 2 ≤ w) : 20 * w ≤ 16 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ w hw ih =>
    rw [pow_succ]
    exact (show 20 * (w + 1) ≤ (20 * w) * 16 by omega).trans (Nat.mul_le_mul_right _ ih)

/-- Twelve word draws suffice even when the birth can encounter up to three
times the maximum snapshot population. No bound on the number of births
enters this budget. -/
private theorem bounded_gap_round_budget (w : ℕ) (hw : 2 ≤ w) (sizes : List ℕ)
    (hlen : sizes.length ≤ 20 * w) (hsize : ∀ n ∈ sizes, n ≤ (2 ^ w) ^ 2) :
    (sizes.map fun n => (n : ℝ) ^ 2 * (3 * (2 ^ w : ℝ) ^ 2 / (2 ^ w : ℝ) ^ 12)).sum ≤ 1 := by
  let B : ℝ := 2 ^ w
  let ε : ℝ := 3 * B ^ 2 / B ^ 12
  have hB : 0 < B := by positivity
  have hB₄ : 4 ≤ B := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hw
    have h₁ : (4 : ℕ) ≤ 2 ^ w := hh
    dsimp [B]
    exact_mod_cast h₁
  have hB₂ : 3 ≤ B ^ 2 := by nlinarith only [hB₄, sq_nonneg (B - 4)]
  have h (ns : List ℕ) (hm : ∀ n ∈ ns, n ≤ (2 ^ w) ^ 2) :
      (ns.map fun n => (n : ℝ) ^ 2 * ε).sum ≤ (ns.length : ℝ) * (B ^ 4 * ε) := by
    induction ns with
    | nil => simp
    | cons n ns ih =>
      have hn := hm n (by simp)
      have hn' : (n : ℝ) ≤ B ^ 2 := by dsimp [B]; exact_mod_cast hn
      have hp : (n : ℝ) ^ 2 ≤ B ^ 4 := calc
        _ ≤ (B ^ 2) ^ 2 := by gcongr
        _ = _ := by ring
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul, one_mul]
      calc
        _ ≤ B ^ 4 * ε + (ns.length : ℝ) * (B ^ 4 * ε) :=
          add_le_add (mul_le_mul_of_nonneg_right hp (by positivity))
            (ih fun z hz => hm z (List.mem_cons_of_mem _ hz))
        _ = _ := add_comm _ _
  have h16 : (20 : ℝ) * w ≤ (16 : ℝ) ^ w := by exact_mod_cast round_count_le hw
  have h16' : (16 : ℝ) ^ w = B ^ 4 := by
    dsimp [B]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hL : (sizes.length : ℝ) ≤ B ^ 4 :=
    (by exact_mod_cast hlen : (sizes.length : ℝ) ≤ 20 * w).trans (h16.trans_eq h16')
  change (sizes.map fun n => (n : ℝ) ^ 2 * ε).sum ≤ 1
  refine (h sizes hsize).trans ((mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_)
  have hh : B ^ 4 * (B ^ 4 * ε) = 3 / B ^ 2 := by
    dsimp [ε]
    field_simp
  rw [hh, div_le_iff₀ (by positivity : 0 < B ^ 2), one_mul]
  exact hB₂

theorem solution :
    (∀ (M k : ℕ) (_ : 0 < k) (g : Fin k),
      ((Finset.univ : Finset (Fin M)).filter
        fun u => u.val < (M / k) * k ∧ u.val % k = g.val).card = M / k) ∧
    (∀ M k : ℕ,
      ((Finset.univ : Finset (Fin M)).filter fun u => M / k * k ≤ u.val).card = M % k) ∧
    (∀ (α : Type) [DecidableEq α] (S : Finset α) (ε : ℝ), 0 ≤ ε →
      ∀ mass : Finset α → ℝ,
        (∀ B ∈ S.powerset, mass B ≤ ε ^ B.card / ((S.card - B.card).factorial : ℝ)) →
        (∑ B ∈ S.powerset, mass B) ≤
          Real.exp ((S.card : ℝ) ^ 2 * ε) / (S.card.factorial : ℝ)) ∧
    (∀ (w : ℕ), 2 ≤ w → ∀ sizes : List ℕ,
      sizes.length ≤ 20 * w → (∀ n ∈ sizes, n ≤ (2 ^ w) ^ 2) →
      (sizes.map fun n => (n : ℝ) ^ 2 * (3 * (2 ^ w : ℝ) ^ 2 / (2 ^ w : ℝ) ^ 12)).sum ≤ 1) := by
  refine ⟨bounded_gap_fiber, bounded_gap_failure_count, ?_, bounded_gap_round_budget⟩
  intro α _ S ε hε mass h
  exact exceptional_gap_atom_bound S ε hε mass h
