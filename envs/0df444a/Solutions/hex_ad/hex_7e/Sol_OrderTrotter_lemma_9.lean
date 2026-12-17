-- Prove2me | solution 1 for OrderTrotter.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:34:03.573866+00:00
-- url     : https://prove2.me/submissions/81e01361-56fe-4664-9146-bad47ee00aad

import Mathlib
import Definitions.hex_d2.hex_91.Def_OrderTrotter_Commutator

set_option autoImplicit false

open OrderTrotter
namespace L9Aux

variable {R : Type*} [Ring R]

/-- The canonical nested commutator `[Y_a, [Y_{a+1}, …, [Y_{a+m-1}, Y_{a+m}]]]`. -/
def C (Y : ℕ → R) (a m : ℕ) : R := nestedComm (fun i : Fin (m + 1) => Y (a + i))

lemma C_zero (Y : ℕ → R) (a : ℕ) : C Y a 0 = Y a := by
  simp [C, nestedComm]

lemma C_succ (Y : ℕ → R) (a m : ℕ) : C Y a (m + 1) = OrderTrotter.comm (Y a) (C Y (a + 1) m) := by
  have h : Fin.tail (fun i : Fin (m + 2) => Y (a + (i : ℕ))) =
      (fun i : Fin (m + 1) => Y (a + 1 + (i : ℕ))) := by
    funext i; simp only [Fin.tail, Fin.val_succ]; congr 1; omega
  simp only [C, nestedComm]
  rw [h]
  simp

lemma comm_neg_right (x y : R) : OrderTrotter.comm x (-y) = -OrderTrotter.comm x y := by
  simp only [OrderTrotter.comm, mul_neg, neg_mul]; abel

lemma comm_eq_zero_of_commute {x y : R} (h : Commute x y) : OrderTrotter.comm x y = 0 := by
  simp only [OrderTrotter.comm, h.eq, sub_self]

lemma comm_comm_of_commute {x y z : R} (h : Commute x y) :
    OrderTrotter.comm x (OrderTrotter.comm y z) = OrderTrotter.comm y (OrderTrotter.comm x z) := by
  have hxy : x * y = y * x := h.eq
  simp only [OrderTrotter.comm, mul_sub, sub_mul, ← mul_assoc]
  rw [hxy]
  have : z * y * x = z * x * y := by rw [mul_assoc, ← hxy, ← mul_assoc]
  rw [this]
  abel

lemma commute_C (Y : ℕ → R) (x : R) :
    ∀ (m a : ℕ), (∀ i ≤ m, Commute x (Y (a + i))) → Commute x (C Y a m)
  | 0, a, h => by rw [C_zero]; simpa using h 0 le_rfl
  | m + 1, a, h => by
    rw [C_succ]
    have h1 : Commute x (Y a) := by simpa using h 0 (by omega)
    have h2 : Commute x (C Y (a + 1) m) := commute_C Y x m (a + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show a + (i + 1) = a + 1 + i by omega] at this)
    unfold OrderTrotter.comm
    exact (h1.mul_right h2).sub_right (h2.mul_right h1)

lemma right_ext (Y : ℕ → R) :
    ∀ (m a : ℕ), (∀ i < m, Commute (Y (a + m + 1)) (Y (a + i))) →
      OrderTrotter.comm (Y (a + m + 1)) (C Y a m) = -C Y a (m + 1)
  | 0, a, _ => by
    rw [C_zero, C_succ, C_zero]
    simp only [OrderTrotter.comm, add_zero]
    abel
  | m + 1, a, h => by
    rw [C_succ]
    have h0 : Commute (Y (a + (m + 1) + 1)) (Y a) := by simpa using h 0 (by omega)
    rw [comm_comm_of_commute h0]
    have hih := right_ext Y m (a + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show a + (m + 1) + 1 = a + 1 + m + 1 by omega,
        show a + (i + 1) = a + 1 + i by omega] at this
      exact this)
    rw [show a + (m + 1) + 1 = a + 1 + m + 1 by omega, hih, comm_neg_right, ← C_succ]

lemma claim (p : ℕ) (Y : ℕ → R)
    (hY : ∀ k l, k ≤ p → l ≤ p → k + 2 ≤ l → Commute (Y k) (Y l)) :
    ∀ (m : ℕ) (τ : Fin (m + 1) → ℕ), Function.Injective τ → (∀ i, τ i ≤ p) →
      nestedComm (Y ∘ τ) = 0 ∨ ∃ a, (∀ k, (∃ i, τ i = k) ↔ a ≤ k ∧ k ≤ a + m) ∧
        (nestedComm (Y ∘ τ) = C Y a m ∨ nestedComm (Y ∘ τ) = -C Y a m)
  | 0, τ, _, _ => by
    right
    refine ⟨τ 0, fun k => ?_, Or.inl ?_⟩
    · constructor
      · rintro ⟨i, rfl⟩
        have : i = 0 := Fin.fin_one_eq_zero i
        subst this; omega
      · intro hk; exact ⟨0, by omega⟩
    · simp [nestedComm, C_zero]
  | m + 1, τ, hinj, hle => by
    have htinj : Function.Injective (Fin.tail τ) := fun i j hij =>
      Fin.succ_injective _ (hinj hij)
    have hcomm : nestedComm (Y ∘ τ) = OrderTrotter.comm (Y (τ 0)) (nestedComm (Y ∘ Fin.tail τ)) := by
      rw [nestedComm]; rfl
    rcases claim p Y hY m (Fin.tail τ) htinj (fun i => hle _) with h | ⟨a, hr, hv⟩
    · left
      rw [hcomm, h, comm_eq_zero_of_commute (Commute.zero_right _)]
    · set c := τ 0 with hc
      have hcp : c ≤ p := hle 0
      have hamp : a + m ≤ p := by
        obtain ⟨j, hj⟩ := (hr (a + m)).mpr ⟨by omega, le_rfl⟩
        have := hle j.succ
        simp only [Fin.tail] at hj
        omega
      have hcnot : ¬ (a ≤ c ∧ c ≤ a + m) := by
        intro hin
        obtain ⟨j, hj⟩ := (hr c).mpr hin
        simp only [Fin.tail] at hj
        have := hinj (hj.trans hc)
        exact Fin.succ_ne_zero j this
      have hrange : ∀ k, (∃ i, τ i = k) ↔ (c = k ∨ (a ≤ k ∧ k ≤ a + m)) := by
        intro k
        rw [Fin.exists_fin_succ, ← hr k]
        rfl
      by_cases hleft : c + 1 = a
      · right
        refine ⟨c, fun k => ?_, ?_⟩
        · rw [hrange k]; omega
        · rw [hcomm]
          rcases hv with hv | hv
          · left; rw [hv, ← hleft, ← C_succ]
          · right; rw [hv, ← hleft, comm_neg_right, ← C_succ]
      · by_cases hright : c = a + m + 1
        · right
          refine ⟨a, fun k => ?_, ?_⟩
          · rw [hrange k]; omega
          · have hext := right_ext Y m a (fun i hi =>
              hY (a + i) (a + m + 1) (by omega) (by omega) (by omega) |>.symm)
            rw [hcomm]
            rcases hv with hv | hv
            · right; rw [hv, hright, hext]
            · left; rw [hv, hright, comm_neg_right, hext, neg_neg]
        · left
          have hcC : Commute (Y c) (C Y a m) := commute_C Y (Y c) m a (fun i hi => by
            rcases Nat.lt_or_ge c a with hca | hca
            · exact hY c (a + i) hcp (by omega) (by omega)
            · exact (hY (a + i) c (by omega) hcp (by omega)).symm)
          rw [hcomm]
          rcases hv with hv | hv
          · rw [hv, comm_eq_zero_of_commute hcC]
          · rw [hv, comm_neg_right, comm_eq_zero_of_commute hcC, neg_zero]

end L9Aux

open L9Aux in
/-- Lemma 9 (arXiv:2610.03672v1, p. 23), for elements `X_0, …, X_p` of any ring such that
`X_a` and `X_b` commute whenever `|a − b| ≥ 2` (the chain terms `H_j, …, H_{j+p}`): every
nondegenerate nested commutator (each `X_a` exactly once, in the order given by a permutation
`σ`) is `0` or `±[X_0, [X_1, …, [X_{p−1}, X_p]]]`. -/
theorem solution {R : Type*} [Ring R] (p : ℕ) (X : Fin (p + 1) → R)
    (hX : ∀ a b : Fin (p + 1), (a : ℕ) + 2 ≤ b → Commute (X a) (X b))
    (σ : Equiv.Perm (Fin (p + 1))) :
    nestedComm (X ∘ σ) = 0 ∨ nestedComm (X ∘ σ) = nestedComm X ∨
      nestedComm (X ∘ σ) = -nestedComm X := by
  classical
  let Y : ℕ → R := fun k => if h : k < p + 1 then X ⟨k, h⟩ else 0
  have hY : ∀ k l, k ≤ p → l ≤ p → k + 2 ≤ l → Commute (Y k) (Y l) := by
    intro k l hk hl hkl
    simp only [Y, dif_pos (show k < p + 1 by omega), dif_pos (show l < p + 1 by omega)]
    exact hX ⟨k, by omega⟩ ⟨l, by omega⟩ hkl
  have hYX : ∀ i : Fin (p + 1), Y i = X i := by
    intro i; simp only [Y, dif_pos i.isLt, Fin.eta]
  have h1 : nestedComm (X ∘ σ) = nestedComm (Y ∘ (fun i => ((σ i : Fin (p + 1)) : ℕ))) := by
    congr 1; funext i; simp [hYX]
  have h2 : nestedComm X = C Y 0 p := by
    unfold C; congr 1; funext i; simp [hYX]
  rcases claim p Y hY p (fun i => (σ i : ℕ)) (fun i j hij => σ.injective (Fin.ext hij))
      (fun i => Nat.lt_succ_iff.mp (σ i).isLt) with h | ⟨a, hrange, hval⟩
  · left; rw [h1, h]
  · have ha : a = 0 := by
      have := (hrange 0).mp ⟨σ.symm 0, by simp⟩
      omega
    subst ha
    right
    rcases hval with hv | hv
    · left; rw [h1, hv, h2]
    · right; rw [h1, hv, h2]
