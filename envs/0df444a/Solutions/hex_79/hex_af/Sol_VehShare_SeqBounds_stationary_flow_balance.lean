-- Prove2me | solution 1 for VehShare.SeqBounds.stationary_flow_balance
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-12T16:14:04.737739+00:00
-- url     : https://prove2.me/submissions/148aeba2-c0bf-4b26-8a7a-50b73051ffa3

import Mathlib
import Definitions.hex_42.hex_d5.Def_VehShare_SeqBounds_IsStationary

open VehShare.SeqBounds Finset
open scoped BigOperators

/-- Test-function weight: `1` on location `i` and on every transit stage whose
destination is `i`, `0` elsewhere. -/
def vehW {P : Instance} (i : P.L) : Slot P → ℝ
  | Sum.inl a => if a = i then 1 else 0
  | Sum.inr p => if p.1.2 = i then 1 else 0

/-- Test function: the number of vehicles at location `i` plus the number of
vehicles in transit to `i`. -/
noncomputable def vehF {P : Instance} {K : ℕ} (i : P.L) (z : State P K) : ℝ :=
  ∑ x : Slot P, (z.1 x : ℝ) * vehW i x

/-- Increment of the test function caused by a pick-up from `a` to `b`. -/
def vehD {P : Instance} (i a b : P.L) : ℝ :=
  (if b = i then 1 else 0) - (if a = i then 1 else 0)

/-- `∑_z π z * q z a b`, the stationary flow over `a → b`. -/
noncomputable def vehQ {P : Instance} {K : ℕ} (q : Policy P K) (π : State P K → ℝ)
    (a b : P.L) : ℝ :=
  ∑ z, π z * q.1 z a b

lemma veh_move_eq {P : Instance} {K : ℕ} (z : State P K) (a b x : Slot P) :
    (move z a b).1 x =
      if h : 1 ≤ z.1 a then z.1 x - (if x = a then 1 else 0) + (if x = b then 1 else 0)
      else z.1 x := by
  by_cases h : 1 ≤ z.1 a
  · simp only [move, dif_pos h]
  · simp only [move, dif_neg h]

lemma veh_move_val {P : Instance} {K : ℕ} (z : State P K) (a b : Slot P) (h : 1 ≤ z.1 a)
    (x : Slot P) :
    ((move z a b).1 x : ℝ) =
      (z.1 x : ℝ) - (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  rw [veh_move_eq, dif_pos h]
  split_ifs with hxa hxb
  · have hx : 1 ≤ z.1 x := by rw [hxa]; exact h
    have hN : z.1 x - 1 + 1 = z.1 x := by omega
    rw [hN]; ring
  · have hx : 1 ≤ z.1 x := by rw [hxa]; exact h
    have hN : z.1 x - 1 + 0 = z.1 x - 1 := by omega
    rw [hN, Nat.cast_sub hx]; ring
  · have hN : z.1 x - 0 + 1 = z.1 x + 1 := by omega
    rw [hN]; push_cast; ring
  · have hN : z.1 x - 0 + 0 = z.1 x := by omega
    rw [hN]; ring

/-- Change of the test function under a move (with the `if` recording that a move
out of an empty slot does nothing). -/
lemma vehF_move {P : Instance} {K : ℕ} (i : P.L) (z : State P K) (a b : Slot P) :
    vehF i (move z a b) - vehF i z =
      if 1 ≤ z.1 a then vehW i b - vehW i a else 0 := by
  by_cases h : 1 ≤ z.1 a
  · rw [if_pos h]
    unfold vehF
    have hsum : ∀ c : Slot P,
        (∑ x : Slot P, (if x = c then (1 : ℝ) else 0) * vehW i x) = vehW i c := by
      intro c
      rw [Finset.sum_eq_single c]
      · simp
      · intro x _ hx; simp [hx]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    have hpt : ∀ x : Slot P, ((move z a b).1 x : ℝ) * vehW i x
        = (z.1 x : ℝ) * vehW i x
          + ((if x = b then 1 else 0) - (if x = a then 1 else 0)) * vehW i x := by
      intro x
      rw [veh_move_val z a b h x]
      ring
    have hpt2 : ∀ x : Slot P, ((if x = b then 1 else 0) - (if x = a then 1 else 0)) * vehW i x
        = (if x = b then 1 else 0) * vehW i x - (if x = a then 1 else 0) * vehW i x := by
      intro x; ring
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun x _ => hpt2 x), Finset.sum_sub_distrib, hsum b, hsum a]
    ring
  · rw [if_neg h]
    have hm : move z a b = z := by
      unfold move
      rw [dif_neg h]
    rw [hm]; ring

/-! ### Increments of the test function for each kind of transition -/

lemma vehF_pick_inl {P : Instance} {K : ℕ} (i a b : P.L) (z : State P K) :
    vehF i (move z (Sum.inl a) (Sum.inl b)) - vehF i z
      = if 1 ≤ z.1 (Sum.inl a) then vehD i a b else 0 := by
  rw [vehF_move]
  by_cases h : 1 ≤ z.1 (Sum.inl a)
  · rw [if_pos h, if_pos h]
    simp [vehD, vehW]
  · rw [if_neg h, if_neg h]

lemma vehF_pick_inr {P : Instance} {K : ℕ} (i a b : P.L) (s : P.Ph a b)
    (z : State P K) :
    vehF i (move z (Sum.inl a) (Sum.inr ⟨(a, b), s⟩)) - vehF i z
      = if 1 ≤ z.1 (Sum.inl a) then vehD i a b else 0 := by
  rw [vehF_move]
  by_cases h : 1 ≤ z.1 (Sum.inl a)
  · rw [if_pos h, if_pos h]
    simp [vehD, vehW]
  · rw [if_neg h, if_neg h]

lemma vehF_stage {P : Instance} {K : ℕ} (i p q : P.L) (s s' : P.Ph p q)
    (z : State P K) :
    vehF i (move z (Sum.inr ⟨(p, q), s⟩) (Sum.inr ⟨(p, q), s'⟩)) - vehF i z = 0 := by
  rw [vehF_move]
  by_cases h : 1 ≤ z.1 (Sum.inr ⟨(p, q), s⟩)
  · rw [if_pos h]
    simp [vehW]
  · rw [if_neg h]

lemma vehF_drop {P : Instance} {K : ℕ} (i p q : P.L) (s : P.Ph p q)
    (z : State P K) :
    vehF i (move z (Sum.inr ⟨(p, q), s⟩) (Sum.inl q)) - vehF i z = 0 := by
  rw [vehF_move]
  by_cases h : 1 ≤ z.1 (Sum.inr ⟨(p, q), s⟩)
  · rw [if_pos h]
    simp [vehW]
  · rw [if_neg h]

/-- The generator applied to the test function, evaluated in closed form. -/
lemma veh_gen {P : Instance} {K : ℕ} (q : Policy P K) (i : P.L) (z : State P K) :
    gen q.1 (vehF i) z = ∑ a, ∑ b, P.Λ a b * q.1 z a b * vehD i a b := by
  unfold gen
  have hpick : (∑ x : P.L, ∑ y : P.L, P.Λ x y * q.1 z x y *
      ((1 - ∑ s, P.β x y s) * (vehF i (move z (Sum.inl x) (Sum.inl y)) - vehF i z)
        + ∑ s, P.β x y s
            * (vehF i (move z (Sum.inl x) (Sum.inr ⟨(x, y), s⟩)) - vehF i z)))
      = ∑ x : P.L, ∑ y : P.L, P.Λ x y * q.1 z x y * vehD i x y := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    simp only [vehF_pick_inl, vehF_pick_inr]
    by_cases h : 1 ≤ z.1 (Sum.inl x)
    · simp only [if_pos h]
      have hbeta : (∑ s : P.Ph x y, P.β x y s * vehD i x y)
          = (∑ s : P.Ph x y, P.β x y s) * vehD i x y := by
        rw [Finset.sum_mul]
      rw [hbeta]
      ring
    · simp only [if_neg h]
      have hzero : z.1 (Sum.inl x) = 0 := by omega
      have hq : q.1 z x y = 0 := q.2.2 z x y hzero
      simp [hq]
  have hstage : (∑ x : P.L, ∑ y : P.L, ∑ s : P.Ph x y, ∑ s' : P.Ph x y,
        if s = s' then 0 else
          (z.1 (Sum.inr ⟨(x, y), s⟩) : ℝ) * P.r x y s s' *
            (vehF i (move z (Sum.inr ⟨(x, y), s⟩) (Sum.inr ⟨(x, y), s'⟩)) - vehF i z)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro s' _
    by_cases hss : s = s'
    · simp [hss]
    · simp only [if_neg hss]
      rw [vehF_stage]
      ring
  have hdrop : (∑ x : P.L, ∑ y : P.L, ∑ s : P.Ph x y,
        (z.1 (Sum.inr ⟨(x, y), s⟩) : ℝ) * P.e x y s *
          (vehF i (move z (Sum.inr ⟨(x, y), s⟩) (Sum.inl y)) - vehF i z)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro s _
    rw [vehF_drop]
    ring
  rw [hpick, hstage, hdrop]
  ring

theorem solution (P : Instance) (K : ℕ) (q : Policy P K) (π : State P K → ℝ)
    (hπ : IsStationary q π) (i : P.L) :
    (∑ j, ∑ z, π z * q.1 z i j * P.Λ i j = ∑ j, ∑ z, π z * q.1 z j i * P.Λ j i) ∧
      ∑ j, (∑ z, π z * q.1 z i j) * P.Λ i j =
        ∑ j, (∑ z, π z * q.1 z j i) * P.Λ j i := by
  have hgen : ∀ z : State P K,
      gen q.1 (vehF i) z = ∑ a, ∑ b, P.Λ a b * q.1 z a b * vehD i a b :=
    fun z => veh_gen q i z
  have h := hπ.2.2 (vehF i)
  have h2 : ∑ z, π z * (∑ a, ∑ b, P.Λ a b * q.1 z a b * vehD i a b) = 0 := by
    have e : ∑ z, π z * (∑ a, ∑ b, P.Λ a b * q.1 z a b * vehD i a b)
        = ∑ z, π z * gen q.1 (vehF i) z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hgen z]
    rw [e, h]
  have hswap : ∑ z, π z * (∑ a, ∑ b, P.Λ a b * q.1 z a b * vehD i a b)
      = ∑ a, ∑ b, ∑ z, π z * (P.Λ a b * q.1 z a b * vehD i a b) := by
    have e1 : ∑ z, π z * (∑ a, ∑ b, P.Λ a b * q.1 z a b * vehD i a b)
        = ∑ z, ∑ a, ∑ b, π z * (P.Λ a b * q.1 z a b * vehD i a b) := by
      apply Finset.sum_congr rfl
      intro z _
      simp only [Finset.mul_sum]
    rw [e1]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  have hper : ∀ a b : P.L,
      ∑ z, π z * (P.Λ a b * q.1 z a b * vehD i a b)
        = P.Λ a b * vehD i a b * vehQ q π a b := by
    intro a b
    simp only [vehQ]
    have hpt : ∀ z : State P K, π z * (P.Λ a b * q.1 z a b * vehD i a b)
        = P.Λ a b * vehD i a b * (π z * q.1 z a b) := by
      intro z; ring
    simp only [hpt]
    rw [← Finset.mul_sum]
  have hinner : ∑ a, ∑ b, ∑ z, π z * (P.Λ a b * q.1 z a b * vehD i a b)
      = ∑ a, ∑ b, P.Λ a b * vehD i a b * vehQ q π a b := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact hper a b
  have hA : ∀ a : P.L,
      (∑ b, P.Λ a b * (if b = i then (1 : ℝ) else 0) * vehQ q π a b)
        = P.Λ a i * vehQ q π a i := by
    intro a
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hB : (∑ a, ∑ b, P.Λ a b * (if a = i then (1 : ℝ) else 0) * vehQ q π a b)
      = ∑ b, P.Λ i b * vehQ q π i b := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha; simp [ha]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsplit : ∑ a, ∑ b, P.Λ a b * vehD i a b * vehQ q π a b
      = (∑ a, P.Λ a i * vehQ q π a i) - ∑ b, P.Λ i b * vehQ q π i b := by
    have hd : ∀ a b : P.L, P.Λ a b * vehD i a b * vehQ q π a b
        = P.Λ a b * (if b = i then (1 : ℝ) else 0) * vehQ q π a b
          - P.Λ a b * (if a = i then (1 : ℝ) else 0) * vehQ q π a b := by
      intro a b
      simp only [vehD]
      ring
    simp only [hd, Finset.sum_sub_distrib, hA, hB]
  have hkey : ∑ a, P.Λ a i * vehQ q π a i = ∑ b, P.Λ i b * vehQ q π i b := by
    have hchain : (∑ a, P.Λ a i * vehQ q π a i) - ∑ b, P.Λ i b * vehQ q π i b = 0 := by
      rw [← hsplit, ← hinner, ← hswap]
      exact h2
    linarith
  have hkey' : ∑ j, vehQ q π i j * P.Λ i j = ∑ j, vehQ q π j i * P.Λ j i := by
    have e1 : ∑ j, vehQ q π i j * P.Λ i j = ∑ j, P.Λ i j * vehQ q π i j := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    have e2 : ∑ j, vehQ q π j i * P.Λ j i = ∑ j, P.Λ j i * vehQ q π j i := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [e1, e2]
    exact hkey.symm
  have hsecond : ∑ j, (∑ z, π z * q.1 z i j) * P.Λ i j =
      ∑ j, (∑ z, π z * q.1 z j i) * P.Λ j i := by
    simpa only [vehQ] using hkey'
  constructor
  · simpa only [Finset.sum_mul] using hsecond
  · exact hsecond
