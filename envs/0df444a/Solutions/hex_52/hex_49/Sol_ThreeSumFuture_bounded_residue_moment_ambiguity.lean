-- Prove2me | solution 1 for ThreeSumFuture.bounded_residue_moment_ambiguity
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:42:16.823124+00:00
-- url     : https://prove2.me/submissions/9ad3aeba-f3ee-40b4-9d0a-5ddeeaad79b2

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open scoped BigOperators

theorem solution (N R d : ℕ) (hN : 0 < N) (hR : 0 < R)
    (hcount : (N^(d+1)+1)^((d+1)*R*R) < 2^N) :
    ∃ (A B : Finset (Fin N)) (a : Fin N), A.card = B.card ∧
      ¬(a ∈ A ↔ a ∈ B) ∧
      ∀ m, 1 ≤ m → m ≤ R → ∀ r < m, ∀ k ≤ d,
        (∑ x ∈ A.filter (fun x => x.val % m = r), x.val^k) =
        (∑ x ∈ B.filter (fun x => x.val % m = r), x.val^k) := by
  classical
  let stat (A : Finset (Fin N)) (m r k : ℕ) :=
    ∑ x ∈ A.filter (fun x => x.val % m = r), x.val^k
  have bounded (A : Finset (Fin N)) (m r k : ℕ) (hk : k ≤ d) : stat A m r k < N^(d+1)+1 := by
    let T := A.filter (fun x => x.val % m = r)
    have hcard : T.card ≤ N := by simpa using Finset.card_le_univ T
    have hp (x : Fin N) : x.val^k ≤ N^d := (Nat.pow_le_pow_left x.isLt.le k).trans (Nat.pow_le_pow_right hN hk)
    have hsum : (∑ x ∈ T, x.val^k) ≤ N^(d+1) := by
      calc _ ≤ ∑ _x ∈ T, N^d := Finset.sum_le_sum (fun x _ => hp x)
           _ = T.card*N^d := by simp
           _ ≤ N*N^d := Nat.mul_le_mul_right _ hcard
           _ = _ := by rw [pow_succ, Nat.mul_comm]
    exact Nat.lt_succ_of_le hsum
  let enc (A : Finset (Fin N)) (i r : Fin R) (k : Fin (d+1)) : Fin (N^(d+1)+1) :=
    ⟨stat A (i.val+1) r.val k.val, bounded A _ _ _ (by omega)⟩
  have noninj : ¬Function.Injective enc := by
    intro hi
    have hc := Fintype.card_le_of_injective enc hi
    simp only [Fintype.card_finset, Fintype.card_fun, Fintype.card_fin, ← pow_mul] at hc
    exact (not_le_of_gt hcount) hc
  obtain ⟨A, B, hne, he⟩ : ∃ A B, A ≠ B ∧ enc A = enc B := by
    by_contra! h
    exact noninj (fun A B hEq => by by_contra hNe; exact h A B hNe hEq)
  obtain ⟨a, ha⟩ : ∃ a, ¬(a∈A ↔ a∈B) := by
    by_contra! h
    exact hne (Finset.ext h)
  have allstats (m : ℕ) (hm : 1 ≤ m) (hmax : m ≤ R) (r : ℕ) (hr : r < m) (k : ℕ) (hk : k ≤ d) :
      stat A m r k = stat B m r k := by
    let i : Fin R := ⟨m-1, by omega⟩
    let j : Fin R := ⟨r, by omega⟩
    let t : Fin (d+1) := ⟨k, by omega⟩
    have eqval := congrArg (fun f : Fin R → Fin R → Fin (d+1) → Fin (N^(d+1)+1) => (f i j t).val) he
    change stat A (m-1+1) r k = stat B (m-1+1) r k at eqval
    simpa only [Nat.sub_add_cancel hm] using eqval
  refine ⟨A, B, a, ?_, ha, allstats⟩
  simpa [stat, Nat.mod_one] using allstats 1 le_rfl hR 0 (by decide) 0 (Nat.zero_le _)
