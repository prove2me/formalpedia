-- Prove2me | solution 1 for P12_Soft2Majority
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:58:04.561953+00:00
-- url     : https://prove2.me/submissions/ebdb4ff6-2540-494c-977e-6bfad561ce39

import Definitions.hex_64.hex_d9.Def_P12_Soft2MajorityModel

namespace P13Soft2Majority

theorem litCombine {α : Type} (x y z : α → Bool) (l : Lit α) :
    eval (combine x y z) l = maj (eval x l) (eval y l) (eval z l) := by
  rcases l with ⟨i,s⟩
  unfold eval combine maj
  cases s <;> cases x i <;> cases y i <;> cases z i <;> rfl

theorem primitiveBound (a b c d e f : Bool) :
    miss (maj a b c) (maj d e f) ≤ miss a d + miss b e + miss c f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem clauseBound {α : Type} (x y z : α → Bool) (c : Clause α) :
    penalty (combine x y z) c ≤ penalty x c + penalty y c + penalty z c := by
  unfold penalty
  rw [litCombine,litCombine]
  exact primitiveBound _ _ _ _ _ _

theorem weightedBound {α : Type} (cs : List (Clause α × Nat)) (x y z : α → Bool) :
    cost cs (combine x y z) ≤ cost cs x + cost cs y + cost cs z := by
  induction cs with
  | nil => simp [cost]
  | cons head tail ih =>
    rcases head with ⟨c,w⟩
    have h := Nat.mul_le_mul_left w (clauseBound x y z c)
    simp only [Nat.mul_add] at h
    simp only [cost]
    omega

theorem hardBound {α : Type} {hard : List (Clause α)} {x y z : α → Bool}
    (hx : feasible hard x) (hy : feasible hard y) (hz : feasible hard z) :
    feasible hard (combine x y z) := by
  intro c hc
  have h := clauseBound x y z c
  rw [hx c hc, hy c hc, hz c hc] at h
  omega

theorem projectedMajority {α β : Type} (embed : β → α) (hard : List (Clause α))
    (soft : List (Clause α × Nat)) (g : (β → Bool) → Nat) (h : exactCost embed hard soft g)
    (x y z : β → Bool) : g (combine x y z) ≤ g x + g y + g z := by
  obtain ⟨a,ha,fa,ca⟩ := (h x).1
  obtain ⟨b,hb,fb,cb⟩ := (h y).1
  obtain ⟨c,hc,fc,cc⟩ := (h z).1
  have res : ∀ i, combine a b c (embed i) = combine x y z i := by
    intro i
    simp only [combine,ha i,hb i,hc i]
  have h₁ := (h (combine x y z)).2 (combine a b c) res (hardBound fa fb fc)
  have h₂ := weightedBound soft a b c
  rw [ca,cb,cc] at h₂
  exact Nat.le_trans h₁ h₂

def unit (j i : Fin 3) : Bool := i == j

theorem lower (m : Mode) (s e : Nat) (h : attainable m s e) : s ≤ factor m * e := by
  obtain ⟨α,embed,hard,soft,g,hex,hfit⟩ := h
  have hm := projectedMajority embed hard soft g hex (unit 0) (unit 1) (unit 2)
  have hz : combine (unit 0) (unit 1) (unit 2) = fun _ => false := by
    funext i
    revert i
    unfold combine unit maj
    decide
  rw [hz] at hm
  have h0 := hfit (fun _ => false)
  have ha := hfit (unit 0)
  have hb := hfit (unit 1)
  have hc := hfit (unit 2)
  have z : squareGap (fun _ => false) = 1 := by decide
  have a : squareGap (unit 0) = 0 := by decide
  have b : squareGap (unit 1) = 0 := by decide
  have c : squareGap (unit 2) = 0 := by decide
  cases m <;> simp only [factor, z, a, b, c, Nat.mul_one, Nat.mul_zero] at h0 ha hb hc ⊢ <;> omega

theorem witnesses (m : Mode) : exactCost id [] (witness m) (cost (witness m)) ∧
    Fits m 12 (best m) (cost (witness m)) := by
  constructor
  · intro x
    refine ⟨⟨x, fun _ => rfl, by simp [feasible], rfl⟩, ?_⟩
    intro w hw _
    have he : w = x := funext hw
    subst w
    exact Nat.le_refl _
  · intro x
    cases m <;>
      simp only [witness, clauses, pairClauses, List.cons_append, List.nil_append, cost,
        penalty, eval, squareGap, best] <;>
      cases x 0 <;> cases x 1 <;> cases x 2 <;> decide

theorem thresholds (m : Mode) (e : Nat) : attainable m 12 e ↔ best m ≤ e := by
  constructor
  · intro h
    have hmin := lower m 12 e h
    cases m <;> simp only [factor, best] at hmin ⊢ <;> omega
  · intro he
    obtain ⟨hex,hfit⟩ := witnesses m
    refine ⟨Fin 3, id, [], witness m, cost (witness m), hex, ?_⟩
    intro x
    have hx := hfit x
    cases m <;> simp only [best] at hx he ⊢ <;> omega

end P13Soft2Majority

open P13Soft2Majority

theorem solution : P13Soft2Majority.Statement :=
  ⟨projectedMajority, lower, witnesses, thresholds⟩
