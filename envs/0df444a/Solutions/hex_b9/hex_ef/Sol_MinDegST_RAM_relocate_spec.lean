-- Prove2me | solution 1 for MinDegST.RAM.relocate_spec
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:00:03.047875+00:00
-- url     : https://prove2.me/submissions/8a17e399-9c42-4fba-b075-2c07840344a0

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem natAbs_le_of_nonneg {x : ℤ} {V : ℕ} (h0 : 0 ≤ x) (h : x ≤ V) : x.natAbs ≤ V := by
  omega

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

theorem r_skip (h : Q 0 σ) : Runs V .skip σ Q := ⟨0, _, .skip σ, h⟩

theorem r_const {d : ℕ} {c : ℤ} (hv : c.natAbs ≤ V) (h : Q 1 (update σ d c)) :
    Runs V (.const d c) σ Q := ⟨1, _, .const d c σ hv, h⟩

theorem r_add {d a b : ℕ} (hv : (σ a + σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a + σ b))) :
    Runs V (.add d a b) σ Q := ⟨1, _, .add d a b σ hv, h⟩

theorem r_sub {d a b : ℕ} (hv : (σ a - σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a - σ b))) :
    Runs V (.sub d a b) σ Q := ⟨1, _, .sub d a b σ hv, h⟩

theorem r_div {d a b : ℕ} (hv : (σ a / σ b).natAbs ≤ V) (h : Q 1 (update σ d (σ a / σ b))) :
    Runs V (.div d a b) σ Q := ⟨1, _, .div d a b σ hv, h⟩

theorem r_load {d a : ℕ} (h : Q 1 (update σ d (σ (σ a).toNat))) : Runs V (.load d a) σ Q :=
  ⟨1, _, .load d a σ, h⟩

theorem r_store {a s : ℕ} (h : Q 1 (update σ (σ a).toNat (σ s))) : Runs V (.store a s) σ Q :=
  ⟨1, _, .store a s σ, h⟩

end rules

/-- **While rule** with an invariant `I` and a potential `Φ` that pays for every iteration
(body cost plus the two jumps). Amortized loop bounds are expressed through `Φ`. -/
theorem r_while {V x y : ℕ} {body : Stmt} {σ : Regs} {Q : ℕ → Regs → Prop}
    (I : Regs → Prop) (Φ : Regs → ℕ) (h0 : I σ)
    (hstep : ∀ σ, I σ → σ x < σ y →
      Runs V body σ (fun k σ' => I σ' ∧ k + 2 + Φ σ' ≤ Φ σ))
    (hQ : ∀ k σ', I σ' → ¬ σ' x < σ' y → k + Φ σ' ≤ Φ σ + 1 → Q k σ') :
    Runs V (.whilelt x y body) σ Q := by
  have key : ∀ n σ, Φ σ = n → I σ → ∃ k σ', Exec V (.whilelt x y body) σ k σ' ∧
      I σ' ∧ ¬ σ' x < σ' y ∧ k + Φ σ' ≤ Φ σ + 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro σ hn hI
      by_cases hc : σ x < σ y
      · obtain ⟨k1, σ1, h1, hI1, hk1⟩ := hstep σ hI hc
        obtain ⟨k2, σ2, h2, hI2, hc2, hk2⟩ := ih (Φ σ1) (by omega) σ1 rfl hI1
        exact ⟨k1 + k2 + 2, σ2, .while_step _ _ _ _ _ _ _ _ hc h1 h2, hI2, hc2, by omega⟩
      · exact ⟨1, σ, .while_done _ _ _ _ hc, hI, hc, by omega⟩
  obtain ⟨k, σ', h1, h2, h3, h4⟩ := key _ σ rfl h0
  exact ⟨k, σ', h1, hQ k σ' h2 h3 h4⟩

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem exec_bounded {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    Bounded V σ → Bounded V σ' := by
  induction h with
  | skip σ => exact id
  | const d c σ hv => exact fun hb => bounded_update hb d hv
  | copy d s σ => exact fun hb => bounded_update hb d (hb s)
  | add d a b σ hv => exact fun hb => bounded_update hb d hv
  | sub d a b σ hv => exact fun hb => bounded_update hb d hv
  | mul d a b σ hv => exact fun hb => bounded_update hb d hv
  | div d a b σ hv => exact fun hb => bounded_update hb d hv
  | mod d a b σ hv => exact fun hb => bounded_update hb d hv
  | load d a σ => exact fun hb => bounded_update hb d (hb _)
  | store a s σ => exact fun hb => bounded_update hb _ (hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)
  | ifle_t x y s t σ σ' k _ _ ih => exact ih
  | ifle_f x y s t σ σ' k _ _ ih => exact ih
  | while_done x y body σ _ => exact id
  | while_step x y body σ σ₁ σ₂ k₁ k₂ _ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)

/-- Boundedness of the registers is preserved and may be added to any postcondition. -/
theorem r_bounded {s : Stmt} (hb : Bounded V σ) (h : Runs V s σ Q) :
    Runs V s σ (fun k σ' => Q k σ' ∧ Bounded V σ') := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, h2, exec_bounded h1 hb⟩

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem r_doubles {V : ℕ} (x : ℕ) (t : ℕ) (σ : Regs) (h2 : σ 2 = x) (hV : 2 ^ t * x ≤ V)
    (Q : ℕ → Regs → Prop)
    (hQ : ∀ σ' : Regs, σ' 2 = (2 ^ t * x : ℕ) → (∀ j, j ≠ 2 → σ' j = σ j) → Q t σ') :
    Runs V (doubles t) σ Q := by
  induction t generalizing Q with
  | zero => exact r_skip (hQ σ (by simpa using h2) (fun _ _ => rfl))
  | succ t ih =>
    have e : 2 ^ (t + 1) * x = 2 ^ t * x + 2 ^ t * x := by ring
    refine r_seq (ih (by omega) _ ?_)
    intro σ' h2' hf
    have hsum : σ' 2 + σ' 2 = ((2 ^ (t + 1) * x : ℕ) : ℤ) := by
      rw [h2', e, Nat.cast_add]
    refine r_add (by rw [hsum, Int.natAbs_natCast]; exact hV) ?_
    refine hQ _ ?_ ?_
    · rw [update_self, hsum]
    · intro j hj
      rw [update_of_ne hj, hf j hj]

theorem r_saveRegs {V : ℕ} (A t : ℕ) (σ : Regs) (hA : 64 ≤ A) (ht : t ≤ 29)
    (h0 : σ 0 = 1) (h2 : σ 2 = (A + 2 : ℕ)) (hV : A + 31 ≤ V)
    (Q : ℕ → Regs → Prop)
    (hQ : ∀ σ' : Regs, σ' 2 = (A + 2 + t : ℕ) → (∀ j < t, σ' (A + j + 3) = σ (j + 3)) →
      (∀ a, a ≠ 2 → (a < A + 3 ∨ A + 3 + t ≤ a) → σ' a = σ a) → Q (t * 2) σ') :
    Runs V (saveRegs t) σ Q := by
  induction t generalizing Q with
  | zero =>
    exact r_skip (hQ σ (by simpa using h2) (fun j hj => by omega) (fun _ _ _ => rfl))
  | succ t ih =>
    refine r_seq (ih (by omega) _ ?_)
    intro σ1 h21 hsav hf
    have h01 : σ1 0 = 1 := by rw [hf 0 (by omega) (by omega), h0]
    have hsum : σ1 2 + σ1 0 = ((A + 3 + t : ℕ) : ℤ) := by rw [h21, h01]; omega
    refine r_seq (r_add (by rw [hsum, Int.natAbs_natCast]; omega) (r_store ?_))
    rw [hsum]
    simp (disch := omega) only [update_self, update_of_ne, Int.toNat_natCast]
    rw [show t * 2 + (1 + 1) = (t + 1) * 2 by omega]
    refine hQ _ ?_ ?_ ?_
    · simp (disch := omega) only [update_self, update_of_ne]
      congr 1; omega
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · simp (disch := omega) only [update_of_ne]
        exact hsav j hj'
      · rw [show A + j + 3 = A + 3 + j by omega, update_self]
        exact hf _ (by omega) (by omega)
    · intro a ha2 ha
      simp (disch := omega) only [update_of_ne]
      exact hf a ha2 (by omega)

theorem r_copySaved {V : ℕ} (A B t : ℕ) (σ : Regs) (hA : 64 ≤ A) (hB : B = A + 32) (ht : t ≤ 32)
    (h1 : σ 1 = B) (h2 : σ 2 = A) (hb : Bounded V σ) (hV : B + 32 ≤ V)
    (Q : ℕ → Regs → Prop)
    (hQ : ∀ σ' : Regs, σ' 1 = B → σ' 2 = A → (∀ j < t, σ' (B + j) = σ (A + j)) →
      (∀ a, a ≠ 3 → a ≠ 4 → a ≠ 5 → (a < B ∨ B + t ≤ a) → σ' a = σ a) → Bounded V σ' →
      Q (t * 5) σ') :
    Runs V (copySaved t) σ Q := by
  induction t generalizing Q with
  | zero =>
    exact r_skip (hQ σ h1 h2 (fun j hj => by omega) (fun _ _ _ _ _ => rfl) hb)
  | succ t ih =>
    refine r_seq (ih (by omega) _ ?_)
    intro σ1 h11 h21 hc hf hb1
    refine r_seq (r_const (by omega) ?_)
    have hbu1 : Bounded V (update σ1 3 (t : ℤ)) := bounded_update hb1 _ (by omega)
    have e1 : (update σ1 3 (t : ℤ)) 2 + (update σ1 3 (t : ℤ)) 3 = ((A + t : ℕ) : ℤ) := by
      simp (disch := omega) only [update_self, update_of_ne, h21]; omega
    refine r_seq (r_add (by rw [e1, Int.natAbs_natCast]; omega) (r_seq (r_load ?_)))
    rw [e1]
    simp (disch := omega) only [update_self, Int.toNat_natCast, update_of_ne]
    have hbu2 : Bounded V (update (update (update σ1 3 (t : ℤ)) 4 ((A + t : ℕ) : ℤ)) 5
        (σ1 (A + t))) :=
      bounded_update (bounded_update hbu1 _ (by omega)) _ (hb1 _)
    have e2 : ∀ τ : Regs, τ 1 = B → τ 3 = t → τ 1 + τ 3 = ((B + t : ℕ) : ℤ) := by
      intro τ a b; rw [a, b]; omega
    have e3 := e2 (update (update (update σ1 3 (t : ℤ)) 4 ((A + t : ℕ) : ℤ)) 5 (σ1 (A + t)))
      (by simp (disch := omega) only [update_of_ne, h11])
      (by simp (disch := omega) only [update_self, update_of_ne])
    refine r_seq (r_add (by rw [e3, Int.natAbs_natCast]; omega) (r_store ?_))
    rw [e3]
    simp (disch := omega) only [update_self, Int.toNat_natCast, update_of_ne]
    rw [show t * 5 + (1 + (1 + (1 + (1 + 1)))) = (t + 1) * 5 by omega]
    refine hQ _ ?_ ?_ ?_ ?_ ?_
    · simp (disch := omega) only [update_self, update_of_ne, h11]
    · simp (disch := omega) only [update_self, update_of_ne, h21]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · simp (disch := omega) only [update_of_ne]
        exact hc j hj'
      · rw [update_self]
        exact hf _ (by omega) (by omega) (by omega) (by omega)
    · intro a ha3 ha4 ha5 ha
      simp (disch := omega) only [update_of_ne]
      exact hf a ha3 ha4 ha5 (by omega)
    · refine bounded_update (bounded_update hbu2 _ (by omega)) _ (hb1 _)

set_option maxHeartbeats 1600000 in
theorem r_relocate_aux {V : ℕ} (σ : Regs) (L x : ℕ) (hL : 1 ≤ L) (h0 : σ 0 = L) (h2 : σ 2 = x)
    (hb : Bounded V σ) (hV : 32 * (x + 2 * L) + L + 70 ≤ V) (Q : ℕ → Regs → Prop)
    (hQ : ∀ k, ∀ σ' : Regs, ∀ B : ℕ, k ≤ 6 * L + 300 → B = 32 * (x + 2 * L) + 32 →
      σ' 0 = L → σ' 1 = B → (∀ p, p ≤ L ∨ p < 32 → σ' (B + p) = σ p) →
      (∀ a, B + L + 32 ≤ a → σ a = 0 → σ' a = 0) → Q k σ') :
    Runs V relocate σ Q := by
  obtain ⟨A, hA⟩ : ∃ A, A = 32 * (x + 2 * L) := ⟨_, rfl⟩
  have hA64 : 64 ≤ A := by omega
  have hAL : L < A := by omega
  unfold relocate
  have e1 : σ 2 + σ 0 = ((x + L : ℕ) : ℤ) := by rw [h2, h0]; omega
  refine r_seq (r_add (by rw [e1, Int.natAbs_natCast]; omega) ?_)
  rw [e1]
  clear e1
  have e2 : (update σ 2 ((x + L : ℕ) : ℤ)) 2 + (update σ 2 ((x + L : ℕ) : ℤ)) 0
      = ((x + 2 * L : ℕ) : ℤ) := by
    simp (disch := omega) only [update_self, update_of_ne, h0]; omega
  refine r_seq (r_add (by rw [e2, Int.natAbs_natCast]; omega) ?_)
  rw [e2, update_idem]
  clear e2
  refine r_seq (r_doubles (x + 2 * L) 5 _ (by rw [update_self]) (by omega) _ ?_)
  intro σ1 h21 f1
  have h21' : σ1 2 = (A : ℕ) := by rw [h21, hA]; norm_num
  have f1' : ∀ j, j ≠ 2 → σ1 j = σ j := fun j hj => by rw [f1 j hj, update_of_ne hj]
  -- store R[0], set up the unit register, store R[1]
  refine r_seq (r_store ?_)
  rw [h21', Int.toNat_natCast, f1' 0 (by omega), h0]
  refine r_seq (r_const (by omega) ?_)
  have e3 : (update (update σ1 A (L : ℤ)) 0 1) 2 + (update (update σ1 A (L : ℤ)) 0 1) 0
      = ((A + 1 : ℕ) : ℤ) := by
    simp (disch := omega) only [update_self, update_of_ne, h21']; omega
  refine r_seq (r_add (by rw [e3, Int.natAbs_natCast]; omega) (r_seq (r_store ?_)))
  rw [e3]
  clear e3
  simp (disch := omega) only [update_self, Int.toNat_natCast, update_of_ne]
  rw [f1' 1 (by omega)]
  obtain ⟨σ2, hσ2⟩ : ∃ τ : Regs, τ = update (update (update (update σ1 A (L : ℤ)) 0 1) 2
      ((A + 1 : ℕ) : ℤ)) (A + 1) (σ 1) := ⟨_, rfl⟩
  rw [← hσ2]
  have g22 : σ2 2 = (A + 1 : ℕ) := by
    rw [hσ2]; simp (disch := omega) only [update_self, update_of_ne]
  have g20 : σ2 0 = 1 := by
    rw [hσ2]; simp (disch := omega) only [update_self, update_of_ne]
  have g2A : σ2 A = L := by
    rw [hσ2]; simp (disch := omega) only [update_self, update_of_ne]
  have g2A1 : σ2 (A + 1) = σ 1 := by rw [hσ2, update_self]
  have g2f : ∀ a, a ≠ 0 → a ≠ 2 → a ≠ A → a ≠ A + 1 → σ2 a = σ a := by
    intro a a0 a2 aA aA1
    rw [hσ2]; simp (disch := omega) only [update_of_ne]
    exact f1' a a2
  have e4 : σ2 2 + σ2 0 = ((A + 2 : ℕ) : ℤ) := by rw [g22, g20]; omega
  refine r_seq (r_add (by rw [e4, Int.natAbs_natCast]; omega) ?_)
  rw [e4]
  clear e4
  -- save registers 3..31
  refine r_seq (r_saveRegs A 29 _ hA64 le_rfl
    (by rw [update_of_ne (by omega), g20]) (by rw [update_self]) (by omega) _ ?_)
  intro σ3 h32 hsav f3
  have f3' : ∀ a, a ≠ 2 → (a < A + 3 ∨ A + 32 ≤ a) → σ3 a = σ2 a := by
    intro a a2 ha
    rw [f3 a a2 (by omega), update_of_ne a2]
  have s3 : ∀ j, 3 ≤ j → j < 32 → σ3 (A + j) = σ j := by
    intro j j3 j32
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 3 := ⟨j - 3, by omega⟩
    rw [show A + (i + 3) = A + i + 3 by omega, hsav i (by omega), update_of_ne (by omega),
      g2f _ (by omega) (by omega) (by omega) (by omega)]
  have s30 : σ3 A = L := by rw [f3' A (by omega) (by omega), g2A]
  have s31 : σ3 (A + 1) = σ 1 := by rw [f3' (A + 1) (by omega) (by omega), g2A1]
  -- recover A and R[2]
  refine r_seq (r_const (by omega) ?_)
  have e5 : (update σ3 3 (31 : ℤ)) 2 - (update σ3 3 (31 : ℤ)) 3 = ((A : ℕ) : ℤ) := by
    simp (disch := omega) only [update_self, update_of_ne, h32]; omega
  refine r_seq (r_sub (by rw [e5, Int.natAbs_natCast]; omega) ?_)
  rw [e5]
  clear e5
  refine r_seq (r_load (r_seq (r_const (by omega) ?_)))
  have hl : (update (update σ3 3 (31 : ℤ)) 2 (A : ℤ))
      ((update (update σ3 3 (31 : ℤ)) 2 (A : ℤ)) 2).toNat = (L : ℤ) := by
    rw [update_self, Int.toNat_natCast]
    simp (disch := omega) only [update_of_ne, s30]
  rw [hl]
  clear hl
  obtain ⟨σ4, hσ4⟩ : ∃ τ : Regs, τ = update (update (update (update σ3 3 (31 : ℤ)) 2 (A : ℤ)) 4
      (L : ℤ)) 3 32 := ⟨_, rfl⟩
  rw [← hσ4]
  have g42 : σ4 2 = (A : ℕ) := by
    rw [hσ4]; simp (disch := omega) only [update_self, update_of_ne]
  have g43 : σ4 3 = 32 := by rw [hσ4, update_self]
  have g44 : σ4 4 = L := by
    rw [hσ4]; simp (disch := omega) only [update_self, update_of_ne]
  have g4f : ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → σ4 a = σ3 a := by
    intro a a2 a3 a4
    rw [hσ4]; simp (disch := omega) only [update_of_ne]
  have e6 : σ4 2 / σ4 3 = ((x + 2 * L : ℕ) : ℤ) := by rw [g42, g43, hA]; omega
  refine r_seq (r_div (by rw [e6, Int.natAbs_natCast]; omega) ?_)
  rw [e6]
  clear e6
  have e7 : (update σ4 5 ((x + 2 * L : ℕ) : ℤ)) 5 - (update σ4 5 ((x + 2 * L : ℕ) : ℤ)) 4
      = ((x + L : ℕ) : ℤ) := by
    simp (disch := omega) only [update_self, update_of_ne, g44]; omega
  refine r_seq (r_sub (by rw [e7, Int.natAbs_natCast]; omega) ?_)
  rw [e7, update_idem]
  clear e7
  have e8 : (update σ4 5 ((x + L : ℕ) : ℤ)) 5 - (update σ4 5 ((x + L : ℕ) : ℤ)) 4
      = ((x : ℕ) : ℤ) := by
    simp (disch := omega) only [update_self, update_of_ne, g44]; omega
  refine r_seq (r_sub (by rw [e8, Int.natAbs_natCast]; omega) ?_)
  rw [e8, update_idem]
  clear e8
  refine r_seq (r_const (by omega) ?_)
  have e9 : (update (update σ4 5 (x : ℤ)) 3 (2 : ℤ)) 2 + (update (update σ4 5 (x : ℤ)) 3 (2 : ℤ)) 3
      = ((A + 2 : ℕ) : ℤ) := by
    simp (disch := omega) only [update_self, update_of_ne, g42]; omega
  refine r_seq (r_add (by rw [e9, Int.natAbs_natCast]; omega) (r_seq (r_store ?_)))
  rw [e9]
  clear e9
  simp (disch := omega) only [update_self, Int.toNat_natCast, update_of_ne, update_idem]
  refine r_seq (r_const (by omega) ?_)
  obtain ⟨σ5, hσ5⟩ : ∃ τ : Regs, τ = update (update (update (update σ4 5 (x : ℤ)) 3
      ((A + 2 : ℕ) : ℤ)) (A + 2) (x : ℤ)) 3 32 := ⟨_, rfl⟩
  rw [← hσ5]
  have g52 : σ5 2 = (A : ℕ) := by
    rw [hσ5]; simp (disch := omega) only [update_self, update_of_ne, g42]
  have g53 : σ5 3 = 32 := by rw [hσ5, update_self]
  have g5s : ∀ j < 32, σ5 (A + j) = σ j := by
    intro j hj
    rcases eq_or_ne j 2 with rfl | h
    · rw [hσ5]; simp (disch := omega) only [update_self, update_of_ne, h2]
    · have hj5 : σ5 (A + j) = σ3 (A + j) := by
        rw [hσ5]; simp (disch := omega) only [update_of_ne]
        exact g4f _ (by omega) (by omega) (by omega)
      rw [hj5]
      rcases (by omega : j = 0 ∨ j = 1 ∨ 3 ≤ j) with rfl | rfl | h3
      · rw [Nat.add_zero, s30, h0]
      · rw [s31]
      · exact s3 j h3 hj
  have g5f : ∀ a, 32 ≤ a → (a < A ∨ A + 32 ≤ a) → σ5 a = σ a := by
    intro a ha haA
    rw [hσ5]; simp (disch := omega) only [update_of_ne]
    rw [g4f a (by omega) (by omega) (by omega), f3' a (by omega) (by omega),
      g2f a (by omega) (by omega) (by omega) (by omega)]
  have b5 : Bounded V σ5 := by
    intro a
    by_cases h32a : a < 32
    · rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ 6 ≤ a) with
        rfl | rfl | rfl | rfl | rfl | rfl | h6
      · have : σ5 0 = 1 := by
          rw [hσ5]; simp (disch := omega) only [update_of_ne]
          rw [g4f 0 (by omega) (by omega) (by omega), f3' 0 (by omega) (by omega), g20]
        rw [this]; show 1 ≤ V; omega
      · have : σ5 1 = σ 1 := by
          rw [hσ5]; simp (disch := omega) only [update_of_ne]
          rw [g4f 1 (by omega) (by omega) (by omega), f3' 1 (by omega) (by omega)]
          rw [hσ2]
          simp (disch := omega) only [update_of_ne, update_self]
          exact f1' 1 (by omega)
        rw [this]; exact hb 1
      · rw [g52, Int.natAbs_natCast]; omega
      · rw [g53]; show 32 ≤ V; omega
      · have : σ5 4 = L := by
          rw [hσ5]; simp (disch := omega) only [update_of_ne, g44]
        rw [this, Int.natAbs_natCast]; omega
      · have : σ5 5 = x := by
          rw [hσ5]; simp (disch := omega) only [update_of_ne, update_self]
        rw [this, Int.natAbs_natCast]; omega
      · have : σ5 a = σ a := by
          rw [hσ5]; simp (disch := omega) only [update_of_ne]
          rw [g4f a (by omega) (by omega) (by omega), f3' a (by omega) (by omega),
            g2f a (by omega) (by omega) (by omega) (by omega)]
        rw [this]; exact hb a
    · by_cases haA : a < A ∨ A + 32 ≤ a
      · rw [g5f a (by omega) haA]; exact hb a
      · obtain ⟨j, rfl⟩ : ∃ j, a = A + j := ⟨a - A, by omega⟩
        rw [g5s j (by omega)]; exact hb j
  obtain ⟨B, hB⟩ : ∃ B, B = A + 32 := ⟨_, rfl⟩
  have e10 : σ5 2 + σ5 3 = ((B : ℕ) : ℤ) := by rw [g52, g53, hB]; omega
  refine r_seq (r_add (by rw [e10, Int.natAbs_natCast]; omega) ?_)
  rw [e10]
  clear e10
  refine r_seq (r_copySaved A B 32 _ hA64 hB le_rfl (by rw [update_self])
    (by rw [update_of_ne (by omega), g52]) (bounded_update b5 _ (by omega)) (by omega) _ ?_)
  intro σ6 h61 h62 c6 f6 b6
  have f6' : ∀ a, a ≠ 1 → a ≠ 3 → a ≠ 4 → a ≠ 5 → (a < B ∨ B + 32 ≤ a) → σ6 a = σ5 a := by
    intro a a1 a3 a4 a5 ha
    rw [f6 a a3 a4 a5 ha, update_of_ne a1]
  have c6' : ∀ j < 32, σ6 (B + j) = σ j := by
    intro j hj
    rw [c6 j hj, update_of_ne (by omega), g5s j hj]
  have s60 : σ6 A = L := by
    rw [f6' A (by omega) (by omega) (by omega) (by omega) (by omega)]
    simpa [h0] using g5s 0 (by omega)
  refine r_seq (r_load (r_seq (r_const (by omega) ?_)))
  rw [h62, Int.toNat_natCast, s60]
  have e11 : (update (update σ6 6 (L : ℤ)) 7 1) 6 + (update (update σ6 6 (L : ℤ)) 7 1) 7
      = ((L + 1 : ℕ) : ℤ) := by
    simp (disch := omega) only [update_self, update_of_ne]; omega
  refine r_seq (r_add (by rw [e11, Int.natAbs_natCast]; omega) (r_seq (r_const (by omega) ?_)))
  rw [e11]
  clear e11
  obtain ⟨σ7, hσ7⟩ : ∃ τ : Regs, τ = update (update (update (update σ6 6 (L : ℤ)) 7 1) 6
      ((L + 1 : ℕ) : ℤ)) 3 32 := ⟨_, rfl⟩
  rw [← hσ7]
  have g7f : ∀ a, a ≠ 3 → a ≠ 6 → a ≠ 7 → σ7 a = σ6 a := by
    intro a a3 a6 a7
    rw [hσ7]; simp (disch := omega) only [update_of_ne]
  have b7 : Bounded V σ7 := by
    have v1 : (L : ℤ).natAbs ≤ V := natAbs_le_of_nonneg (by omega) (by omega)
    have v2 : (1 : ℤ).natAbs ≤ V := natAbs_le_of_nonneg (by omega) (by omega)
    have v3 : ((L + 1 : ℕ) : ℤ).natAbs ≤ V := natAbs_le_of_nonneg (by omega) (by omega)
    have v4 : (32 : ℤ).natAbs ≤ V := natAbs_le_of_nonneg (by omega) (by omega)
    have w1 := bounded_update b6 6 v1
    have w2 := bounded_update w1 7 v2
    have w3 := bounded_update w2 6 v3
    have w4 := bounded_update w3 3 v4
    rw [hσ7]
    exact w4
  -- the copy loop for positions 32..L
  refine r_seq (r_while (V := V) (σ := σ7)
    (I := fun τ => ∃ p : ℕ, 32 ≤ p ∧ (p ≤ L + 1 ∨ p = 32) ∧ τ 3 = p ∧ τ 6 = (L + 1 : ℕ) ∧
      τ 7 = 1 ∧ τ 1 = B ∧ τ 2 = A ∧ Bounded V τ ∧ (∀ q, 32 ≤ q → q < p → τ (B + q) = σ q) ∧
      (∀ a, a ≠ 3 → a ≠ 4 → a ≠ 5 → (a < B + 32 ∨ B + p ≤ a) → τ a = σ7 a))
    (Φ := fun τ => (L + 1 - (τ 3).toNat) * 6) ?_ ?_ ?_)
  · refine ⟨32, le_rfl, Or.inr rfl, by rw [hσ7, update_self]; rfl, ?_, ?_, ?_, ?_, b7,
      fun q a b => by omega, fun a _ _ _ _ => rfl⟩
    · rw [hσ7]; simp (disch := omega) only [update_self, update_of_ne]
    · rw [hσ7]; simp (disch := omega) only [update_self, update_of_ne]
    · rw [g7f 1 (by omega) (by omega) (by omega), h61]
    · rw [g7f 2 (by omega) (by omega) (by omega), h62]
  · rintro τ ⟨p, hp32, hpL, t3, t6, t7, t1, t2, tb, tc, tf⟩ hlt
    have hpL' : p ≤ L := by rw [t3, t6] at hlt; omega
    have hsrc : τ p = σ p := by
      rw [tf p (by omega) (by omega) (by omega) (by omega),
        g7f p (by omega) (by omega) (by omega),
        f6' p (by omega) (by omega) (by omega) (by omega) (by omega), g5f p hp32 (by omega)]
    refine r_seq (r_load ?_)
    rw [t3, Int.toNat_natCast, hsrc]
    have e12 : (update τ 5 (σ p)) 1 + (update τ 5 (σ p)) 3 = ((B + p : ℕ) : ℤ) := by
      simp (disch := omega) only [update_of_ne, t1, t3]; omega
    refine r_seq (r_add (by rw [e12, Int.natAbs_natCast]; omega) (r_seq (r_store ?_)))
    rw [e12]
    clear e12
    simp (disch := omega) only [update_self, Int.toNat_natCast, update_of_ne]
    have e13 : ∀ υ : Regs, υ 3 = p → υ 7 = 1 → υ 3 + υ 7 = ((p + 1 : ℕ) : ℤ) := by
      intro υ a b; rw [a, b]; omega
    have e14 := e13 (update (update (update τ 5 (σ p)) 4 ((B + p : ℕ) : ℤ)) (B + p) (σ p))
      (by simp (disch := omega) only [update_of_ne, t3])
      (by simp (disch := omega) only [update_of_ne, t7])
    refine r_add (by rw [e14, Int.natAbs_natCast]; omega) ?_
    rw [e14]
    clear e14
    refine ⟨⟨p + 1, by omega, Or.inl (by omega), update_self .., ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp (disch := omega) only [update_of_ne, t6]
    · simp (disch := omega) only [update_of_ne, t7]
    · simp (disch := omega) only [update_of_ne, t1]
    · simp (disch := omega) only [update_of_ne, t2]
    · refine bounded_update (bounded_update (bounded_update (bounded_update tb _ (hb p)) _
        (by omega)) _ (hb p)) _ (by omega)
    · intro q hq hqp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hqp with h | rfl
      · simp (disch := omega) only [update_of_ne]
        exact tc q hq h
      · rw [update_of_ne (by omega), update_self]
    · intro a a3 a4 a5 ha
      simp (disch := omega) only [update_of_ne]
      exact tf a a3 a4 a5 (by omega)
    · rw [update_self]
      simp only [Int.toNat_natCast]
      omega
  · rintro k τ ⟨p, hp32, hpL, t3, t6, t7, t1, t2, tb, tc, tf⟩ hnlt hk
    have hpL' : L + 1 ≤ p := by rw [t3, t6] at hnlt; omega
    have hΦ : (σ7 3).toNat = 32 := by rw [hσ7, update_self]; rfl
    simp only [hΦ] at hk
    refine r_load ?_
    have s70 : τ A = L := by
      rw [tf A (by omega) (by omega) (by omega) (by omega),
        g7f A (by omega) (by omega) (by omega), s60]
    rw [t2, Int.toNat_natCast, s70]
    refine hQ _ _ B ?_ (by omega) (update_self ..) ?_ ?_ ?_
    · clear * - hk
      ring_nf at hk ⊢
      omega
    · rw [update_of_ne (by omega), t1]
    · intro q hq
      rw [update_of_ne (by omega)]
      by_cases hq32 : q < 32
      · rw [tf _ (by omega) (by omega) (by omega) (by omega),
          g7f _ (by omega) (by omega) (by omega), c6' q hq32]
      · exact tc q (by omega) (by omega)
    · intro a ha haz
      rw [update_of_ne (by omega), tf a (by omega) (by omega) (by omega) (by omega),
        g7f a (by omega) (by omega) (by omega),
        f6' a (by omega) (by omega) (by omega) (by omega) (by omega),
        g5f a (by omega) (by omega), haz]

/-- `relocate` also preserves boundedness of the registers. -/
theorem chk_relocate_spec {V : ℕ} (σ : Regs) (L x : ℕ) (hL : 1 ≤ L) (h0 : σ 0 = L) (h2 : σ 2 = x)
    (hb : Bounded V σ) (hV : 32 * (x + 2 * L) + L + 70 ≤ V) (Q : ℕ → Regs → Prop)
    (hQ : ∀ k, ∀ σ' : Regs, ∀ B : ℕ, k ≤ 6 * L + 300 → B = 32 * (x + 2 * L) + 32 →
      σ' 0 = L → σ' 1 = B → (∀ p, p ≤ L ∨ p < 32 → σ' (B + p) = σ p) →
      (∀ a, B + L + 32 ≤ a → σ a = 0 → σ' a = 0) → Bounded V σ' → Q k σ') :
    Runs V relocate σ Q := by
  have h := r_relocate_aux (V := V) σ L x hL h0 h2 hb hV
    (fun k σ' => Bounded V σ' → Q k σ') (fun k σ' B a b c d e f hb' => hQ k σ' B a b c d e f hb')
  refine r_mono (r_bounded hb h) ?_
  rintro k σ' ⟨h1, h2⟩
  exact h1 h2

end MinDegST.RAM
end

theorem solution : type_of% @MinDegST.RAM.chk_relocate_spec := @MinDegST.RAM.chk_relocate_spec
