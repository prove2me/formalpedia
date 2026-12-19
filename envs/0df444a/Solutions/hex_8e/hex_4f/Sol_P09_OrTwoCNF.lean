-- Prove2me | solution 1 for P09_OrTwoCNF
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:56:31.080865+00:00
-- url     : https://prove2.me/submissions/79b696f9-e00d-4d26-9a38-7efa22ef7d4e

import Definitions.hex_3f.hex_e4.Def_P09_OrTwoCNFModel

namespace OrTwoCNF
variable {A : Type}

theorem clause_maj_closed (a₁ a₂ a₃ b₁ b₂ b₃ : Bool)
    (h₁ : (a₁ || b₁) = true) (h₂ : (a₂ || b₂) = true)
    (h₃ : (a₃ || b₃) = true) :
    (maj a₁ a₂ a₃ || maj b₁ b₂ b₃) = true := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;>
    cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all [maj]

theorem maj_not (a b c : Bool) : maj (!a) (!b) (!c) = !(maj a b c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem lit_maj (a b c : Var A → Bool) (l : Lit A) :
    evalLit (fun v => maj (a v) (b v) (c v)) l = maj (evalLit a l) (evalLit b l) (evalLit c l) := by
  rcases l with ⟨v, s⟩
  cases s
  · exact (maj_not _ _ _).symm
  · rfl

theorem zero_iff (a : Var A → Bool) (F : Formula A) :
    cost a F ≤ 0 ↔ ∀ d ∈ F, evalClause a d = true := by
  induction F with
  | nil => simp [cost]
  | cons d ds ih =>
    rw [List.forall_mem_cons, ← ih, cost]
    cases evalClause a d <;> simp [penalty]

theorem projection_closed (F : Formula A) : closed F := by
  rintro x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ ⟨w₁,h₁⟩ ⟨w₂,h₂⟩ ⟨w₃,h₃⟩
  let a := assignment x₁ y₁ z₁ w₁
  let b := assignment x₂ y₂ z₂ w₂
  let c := assignment x₃ y₃ z₃ w₃
  refine ⟨fun i => maj (w₁ i) (w₂ i) (w₃ i), ?_⟩
  have he : assignment (maj x₁ x₂ x₃) (maj y₁ y₂ y₃) (maj z₁ z₂ z₃)
      (fun i => maj (w₁ i) (w₂ i) (w₃ i)) = (fun v => maj (a v) (b v) (c v)) := by
    funext v; cases v <;> rfl
  rw [he, zero_iff]
  intro d hd
  unfold evalClause
  rw [lit_maj, lit_maj]
  exact clause_maj_closed _ _ _ _ _ _ ((zero_iff a F).mp h₁ d hd)
    ((zero_iff b F).mp h₂ d hd) ((zero_iff c F).mp h₃ d hd)

theorem impossible (F : Formula A) : ¬ represents F 0 := by
  intro h
  have h₁ := (h true false false).mpr rfl
  have h₂ := (h false true false).mpr rfl
  have h₃ := (h false false true).mpr rfl
  have bad := (h false false false).mp (projection_closed F _ _ _ _ _ _ _ _ _ h₁ h₂ h₃)
  contradiction

theorem one_iff (F : Formula Unit) (k : Nat) (x y z : Bool) :
    projects F k x y z ↔ best F x y z ≤ k := by
  unfold best
  have min_le (m n : Nat) : min m n ≤ k ↔ m ≤ k ∨ n ≤ k := by omega
  rw [min_le]
  constructor
  · rintro ⟨w, hw⟩
    have he : w = fun _ => w () := by funext i; cases i; rfl
    rw [he] at hw
    cases h : w () with
    | false => left; rw [h] at hw; exact hw
    | true => right; rw [h] at hw; exact hw
  · rintro (h | h)
    · exact ⟨fun _ => false, h⟩
    · exact ⟨fun _ => true, h⟩

end OrTwoCNF

open OrTwoCNF

theorem solution : OrTwoCNF.Statement := by
  have table : ∀ x y z, best six x y z = (if x || y || z then 1 else 2) ∧
      best eight x y z = (if x || y || z then 2 else 3) := by decide
  refine ⟨?_, table, ?_, ?_⟩
  · intro A F
    refine ⟨projection_closed F, impossible F, ?_⟩
    intro k hk
    cases k with
    | zero => exact False.elim (impossible F hk)
    | succ n => exact Nat.succ_le_succ (Nat.zero_le n)
  · intro x y z
    rw [one_iff, (table x y z).1]
    cases (x || y || z) <;> decide
  · intro x y z
    rw [one_iff, (table x y z).2]
    cases (x || y || z) <;> decide

#print axioms projection_closed
#print axioms impossible
#print axioms one_iff
#print axioms solution
