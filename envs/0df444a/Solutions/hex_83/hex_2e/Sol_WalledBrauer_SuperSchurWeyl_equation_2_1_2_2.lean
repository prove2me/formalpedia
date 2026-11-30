-- Prove2me | solution 1 for WalledBrauer.SuperSchurWeyl.equation_2_1_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:31:47.66229+00:00
-- url     : https://prove2.me/submissions/90880d82-d3c9-425b-a9d9-f08928c0ada1

import Definitions.hex_7f.hex_95.Def_WalledBrauer_SuperSchurWeyl_Weights
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite

namespace WalledBrauer.SuperSchurWeyl

open WalledBrauer.Blocks

/-- (2.1)–(2.2) (p. 6): `flip_{r,s}` is a bijection from `Σ_{r+s}` onto the walled Brauer
diagrams (so it extends to a vector space isomorphism `ℂΣ_{r+s} ≅ B_{r,s}(δ)`), and
`dim B_{r,s}(δ) = (r + s)!`. -/
theorem _root_.solution (r s : ℕ) :
    Function.Bijective (flipDiag r s) ∧
    Nat.card (WalledDiagram r s) = (r + s).factorial := by
  classical
  let n := r+s
  let N := Node n
  let j : N → N := flipNode r
  have hj (x : N) : j (j x) = x := by
    rcases x with a|a <;> by_cases h : a.val < r <;> simp [j,flipNode,h]
  have hwall (x y : N) :
      ((x.isNorth = y.isNorth → (x.pos.val < r ↔ ¬ y.pos.val < r)) ∧
        (x.isNorth ≠ y.isNorth → (x.pos.val < r ↔ y.pos.val < r))) ↔
        (j x).isNorth ≠ (j y).isNorth := by
    rcases x with a|a <;> rcases y with c|c <;> by_cases ha : a.val < r <;>
      by_cases hc : c.val < r <;> simp [j,flipNode,Node.pos,Node.isNorth,ha,hc]
  have hpinv (σ : Equiv.Perm (Fin n)) (x : N) :
      permPairing σ (permPairing σ x) = x := by
    cases x <;> simp [permPairing]
  have hpopp (σ : Equiv.Perm (Fin n)) (x : N) :
      x.isNorth ≠ (permPairing σ x).isNorth := by
    cases x <;> simp [Node.isNorth,permPairing]
  let K (σ : Equiv.Perm (Fin n)) (x : N) := j (permPairing σ (j x))
  have hval (σ : Equiv.Perm (Fin n)) : (flipDiag r s σ).val = K σ := by
    have opp (x : N) : (j x).isNorth ≠ (j (K σ x)).isNorth := by
      dsimp [K]
      rw [hj]
      exact hpopp σ (j x)
    have hv : IsBrauerDiagram (K σ) ∧ IsWalled r s (K σ) := by
      refine ⟨?_,fun x => (hwall x (K σ x)).mpr (opp x)⟩
      intro x
      constructor
      · dsimp [K]
        rw [hj,hpinv,hj]
      · intro h
        exact opp x (congrArg (fun t : N => (j t).isNorth) h).symm
    have hEq : flipDiag r s σ = (⟨K σ,hv⟩ : WalledDiagram r s) := by
      change (if h : IsBrauerDiagram (K σ) ∧ IsWalled r s (K σ) then
        (⟨K σ,h⟩ : WalledDiagram r s) else WalledDiagram.one r s) = _
      exact dif_pos hv
    exact congrArg (fun d : WalledDiagram r s => d.val) hEq
  have hi : Function.Injective (flipDiag r s) := by
    intro p q hpq
    apply Equiv.ext
    intro a
    have hh := congrArg (fun u : WalledDiagram r s => u.val (j (Sum.inl a))) hpq
    simpa [hval,K,hj,permPairing,Node.pos] using congrArg (fun x : N => (j x).pos) hh
  have hs : Function.Surjective (flipDiag r s) := by
    intro D
    let G (x : N) := j (D.val (j x))
    have hgi (x : N) : G (G x) = x := by
      dsimp [G]
      rw [hj,(D.property.1 (j x)).1,hj]
    have hgo (x : N) : x.isNorth ≠ (G x).isNorth := by
      have hh := (hwall (j x) (D.val (j x))).mp (D.property.2 (j x))
      simpa [G,hj] using hh
    let p (a : Fin n) := (G (Sum.inl a)).pos
    let q (a : Fin n) := (G (Sum.inr a)).pos
    have hnorth (a : Fin n) : G (Sum.inl a) = Sum.inr (p a) := by
      cases h : G (Sum.inl a) with
      | inl c =>
        have hh := hgo (Sum.inl a)
        simp [h,Node.isNorth] at hh
      | inr c => simp [p,h,Node.pos]
    have hsouth (a : Fin n) : G (Sum.inr a) = Sum.inl (q a) := by
      cases h : G (Sum.inr a) with
      | inl c => simp [q,h,Node.pos]
      | inr c =>
        have hh := hgo (Sum.inr a)
        simp [h,Node.isNorth] at hh
    let σ : Equiv.Perm (Fin n) :=
      { toFun := p
        invFun := q
        left_inv := by
          intro a
          have hh := hgi (Sum.inl a)
          rw [hnorth,hsouth] at hh
          exact Sum.inl.inj hh
        right_inv := by
          intro a
          have hh := hgi (Sum.inr a)
          rw [hsouth,hnorth] at hh
          exact Sum.inr.inj hh }
    have hp (x : N) : permPairing σ x = G x := by
      cases x with
      | inl a => exact (hnorth a).symm
      | inr a => exact (hsouth a).symm
    refine ⟨σ,Subtype.ext ?_⟩
    rw [hval]
    funext x
    dsimp [K]
    rw [hp]
    dsimp [G]
    rw [hj,hj]
  let e : Equiv.Perm (Fin n) ≃ WalledDiagram r s := Equiv.ofBijective _ ⟨hi,hs⟩
  refine ⟨⟨hi,hs⟩, ?_⟩
  rw [← Nat.card_congr e]
  simp [n,Nat.card_eq_fintype_card,Fintype.card_perm]


end WalledBrauer.SuperSchurWeyl
