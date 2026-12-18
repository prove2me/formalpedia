-- Prove2me | solution 1 for CalibMechDesign.finiteChannelMarginal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:34:31.609904+00:00
-- url     : https://prove2.me/submissions/5876b867-bf57-41d3-9783-1d236de66d8d

import Mathlib
open Finset Classical

/-- At date n, actions u produce observations b and hidden updates m. Past feedback a can enter
the transition probability. Current feedback arrives after this draw. -/
theorem solution {U A B M : Type*} [Fintype B] [Fintype M] (b0 : B)
    (K : (n : ℕ) → (Fin n → U) → (Fin n → A) → (Fin n → B) → (Fin n → M) → U → B → M → ℝ)
    (hK : ∀ n u a b m v, (fun x : B × M => K n u a b m v x.1 x.2) ∈ stdSimplex ℝ (B × M)) :
    ∃ k : (n : ℕ) → (Fin n → U) → (Fin n → A) → (Fin n → B) → U → B → ℝ,
      (∀ n u a b v, k n u a b v ∈ stdSimplex ℝ B) ∧
      (∀ n (u : Fin n → U) (a : Fin n → A) (b : Fin n → B),
        (∏ i : Fin n, k i.val (fun l => u (l.castLE i.isLt.le)) (fun l => a (l.castLE i.isLt.le))
          (fun l => b (l.castLE i.isLt.le)) (u i) (b i)) =
        ∑ m : Fin n → M, ∏ i : Fin n, K i.val (fun l => u (l.castLE i.isLt.le))
          (fun l => a (l.castLE i.isLt.le)) (fun l => b (l.castLE i.isLt.le))
          (fun l => m (l.castLE i.isLt.le)) (u i) (b i) (m i)) ∧
      ∀ n u a b v (hn : ∀ m y j, y ≠ b0 → K n u a b m v y j = 0),
        ∀ y, k n u a b v y = if y = b0 then 1 else 0 := by
  classical
  let w (n : ℕ) (u : Fin n → U) (a : Fin n → A) (b : Fin n → B) (m : Fin n → M) :=
    ∏ i : Fin n, K i.val (fun l => u (l.castLE i.isLt.le)) (fun l => a (l.castLE i.isLt.le))
      (fun l => b (l.castLE i.isLt.le)) (fun l => m (l.castLE i.isLt.le)) (u i) (b i) (m i)
  let Z n u a b := ∑ m, w n u a b m
  let N n u a b v y := ∑ m, w n u a b m * ∑ j, K n u a b m v y j
  have hw n u a b m : 0 ≤ w n u a b m := prod_nonneg fun i _ => (hK _ _ _ _ _ _).1 ⟨_,_⟩
  have hN n u a b v y : 0 ≤ N n u a b v y :=
    sum_nonneg fun m _ => mul_nonneg (hw ..) (sum_nonneg fun j _ => (hK n u a b m v).1 (y,j))
  have htot n u a b v : ∑ y, N n u a b v y = Z n u a b := by
    dsimp [N,Z]; rw [sum_comm]; apply sum_congr rfl; intro m _
    rw [← mul_sum,← Fintype.sum_prod_type (f := fun x : B × M => K n u a b m v x.1 x.2),(hK ..).2,mul_one]
  let k n u a b v y := if Z n u a b = 0 then (if y = b0 then 1 else 0) else N n u a b v y / Z n u a b
  have hk n u a b v : k n u a b v ∈ stdSimplex ℝ B := by
    by_cases hz : Z n u a b = 0
    · refine ⟨fun y => ?_,by simp [k,hz]⟩; simp [k,hz]; split_ifs <;> norm_num
    · refine ⟨fun y => by simpa [k,hz] using div_nonneg (hN ..) (sum_nonneg fun m _ => hw n u a b m),?_⟩
      simp only [k,if_neg hz,← sum_div,htot,div_self hz]
  have hmul n u a b v y : Z n u a b*k n u a b v y = N n u a b v y := by
    by_cases hz : Z n u a b = 0
    · rw [hz,zero_mul]; apply le_antisymm (hN ..)
      exact (single_le_sum (s := univ) (fun y _ => hN n u a b v y) (mem_univ y)).trans_eq ((htot ..).trans hz)
    · simp [k,hz]; field_simp
  refine ⟨k,hk,?_,?_⟩
  · let L (n : ℕ) (u : Fin n → U) (a : Fin n → A) (b : Fin n → B) :=
      ∏ i : Fin n, k i.val (fun l => u (l.castLE i.isLt.le)) (fun l => a (l.castLE i.isLt.le))
        (fun l => b (l.castLE i.isLt.le)) (u i) (b i)
    have succL (n) (u : Fin (n+1) → U) (a : Fin (n+1) → A) (b : Fin (n+1) → B) :
        L (n+1) u a b = L n (Fin.init u) (Fin.init a) (Fin.init b) *
          k n (Fin.init u) (Fin.init a) (Fin.init b) (u (Fin.last n)) (b (Fin.last n)) := by
      unfold L; rw [Fin.prod_univ_castSucc]; rfl
    change ∀ n u a b, L n u a b = Z n u a b
    intro n; induction n with
    | zero => simp [L,Z,w]
    | succ n ih =>
      intro u a b
      rw [succL,ih,hmul]
      conv_rhs => unfold Z; rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => M)).sum_comp,Fintype.sum_prod_type,sum_comm]
      dsimp only [N]; apply sum_congr rfl; intro m _; rw [mul_sum]
      apply sum_congr rfl; intro j _
      conv_rhs => unfold w; rw [Fin.prod_univ_castSucc]
      congr 1
      · apply prod_congr rfl; intro i _
        congr 1
        · funext l; change m (l.castLE i.isLt.le) = Fin.snoc (α := fun _ : Fin (n+1) => M) m j (l.castLE i.isLt.le).castSucc; exact (Fin.snoc_castSucc (α := fun _ : Fin (n+1) => M) (p := m) (x := j) (i := l.castLE i.isLt.le)).symm
        · change m i = Fin.snoc (α := fun _ : Fin (n+1) => M) m j i.castSucc; simp
      · congr 1
        · funext l; change m l = Fin.snoc (α := fun _ : Fin (n+1) => M) m j l.castSucc; simp
        · simp [Fin.snocEquiv]
  · intro n u a b v hn
    have hzero y (hy : y ≠ b0) : k n u a b v y = 0 := by simp [k,N,fun m j => hn m y j hy,hy]
    intro y; by_cases e : y = b0
    · subst y; rw [if_pos rfl,← (hk n u a b v).2,sum_eq_single b0]
      · intro y _ hy; exact hzero y hy
      · simp
    · simp [e,hzero _ e]
