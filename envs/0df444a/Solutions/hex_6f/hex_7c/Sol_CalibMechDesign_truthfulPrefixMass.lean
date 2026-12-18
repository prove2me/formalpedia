-- Prove2me | solution 1 for CalibMechDesign.truthfulPrefixMass
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:54:57.169837+00:00
-- url     : https://prove2.me/submissions/163959ae-6017-430f-9572-39293a0ebdb5

import Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
open CalibMechDesign CalibMechDesign.PlayTable CalibMechDesign.PrefixOccupation Finset Classical Filter Topology

private theorem massStep {Ω Θ A : Type*} (p : Ω → ℝ) (f : Θ → ℝ) (Q : Chance Ω Θ A)
    (n s) (x : Word Θ A n) (y : Θ × A) :
    mass p f Q (n+1) s (Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y) =
      mass p f Q n s x * (f y.1 * Q n s (fun l => Sum.inl (x l).1) (fun l => (x l).2) (Sum.inl y.1) y.2) := by
  unfold mass; rw [Fin.prod_univ_castSucc,← mul_assoc]; congr 1
  · congr 1; apply prod_congr rfl; intro i _
    simp only [Fin.snoc_castSucc]
    have e (l : Fin i.val) :
        Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y (l.castLE i.castSucc.isLt.le) = x (l.castLE i.isLt.le) :=
      Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Θ × A) (p := x) (x := y) (i := l.castLE i.isLt.le)
    simp only [e]; rfl
  · simp [Fin.snoc_last,show ∀ l : Fin n, Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x y (l.castLE (Fin.last n).isLt.le) = x l from fun l => Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Θ × A) (p := x) (x := y) (i := l)]

theorem solution {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (Q : Chance Ω Θ A) (hQ : ∀ n s m a j, Q n s m a j ∈ stdSimplex ℝ A) :
    let P := mass p f Q
    (∀ n, (fun z : Ω × Word Θ A n => P n z.1 z.2) ∈ stdSimplex ℝ _) ∧
    (∀ k n (e : k ≤ n) (s : Ω) (h : Word Θ A k),
      ∑ x : Word Θ A n, (if take e x = h then P n s x else 0) = P k s h) ∧
    (∀ n s, ∑ x, P n s x = p s) ∧
    (∀ n (t : Fin n → Θ) (s : Ω), ∑ x : Word Θ A n, (if (fun i => (x i).1) = t then P n s x else 0) =
      p s * ∏ i, f (t i)) := by
  classical
  intro P
  have hs n s (x : Word Θ A n) : ∑ v : Θ × A, P (n+1) s (Fin.snoc x v) = P n s x := by
    simp only [P,massStep,Fintype.sum_prod_type,← mul_sum,fun t => (hQ n s (fun l => Sum.inl (x l).1) (fun l => (x l).2) (Sum.inl t)).2,mul_one,hf.2]
  have split (n : ℕ) (g : Word Θ A (n+1) → ℝ) : ∑ x, g x = ∑ x : Word Θ A n, ∑ v, g (Fin.snoc x v) := by
    rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Θ × A)).sum_comp,Fintype.sum_prod_type,sum_comm]; rfl
  have hprefix (k n) (e : k ≤ n) (s) (h : Word Θ A k) :
      ∑ x : Word Θ A n, (if take e x = h then P n s x else 0) = P k s h := by
    induction n,e using Nat.le_induction with
    | base =>
      have e (x : Word Θ A k) : take le_rfl x = x := rfl
      simp only [e,sum_ite_eq',mem_univ,if_true]
    | succ n e ih =>
      rw [split]
      have he (x : Word Θ A n) (v) : take (e.trans (Nat.le_succ n)) (Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x v) = take e x :=
        funext fun l => Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Θ × A) (p := x) (x := v) (i := l.castLE e)
      simpa only [he,sum_ite_irrel,sum_const_zero,hs] using ih
  have total n s : ∑ x, P n s x = p s := by
    induction n with
    | zero => simp [P,mass]
    | succ n ih => rw [split]; simpa only [hs] using ih
  refine ⟨fun n => ⟨fun z => mul_nonneg (hp.1 _) (prod_nonneg fun i _ => mul_nonneg (hf.1 _) ((hQ ..).1 _)),
    by simp only [Fintype.sum_prod_type,total,hp.2]⟩,hprefix,total,?_⟩
  intro n t s
  induction n with
  | zero => simp [P,mass,funext_iff]
  | succ n ih =>
    have he := ih (Fin.init t)
    unfold Fin.init at he
    rw [split,Fin.prod_univ_castSucc,← mul_assoc,← he,sum_mul]
    apply sum_congr rfl; intro x _
    change _ = (if (fun i => (x i).1) = Fin.init t then P n s x else 0) * f (t (Fin.last n))
    have e (v : Θ × A) : (fun i => (Fin.snoc (α := fun _ : Fin (n+1) => Θ × A) x v i).1) = t ↔
        (fun i => (x i).1) = Fin.init t ∧ v.1 = t (Fin.last n) := by
      constructor
      · intro hh; exact ⟨funext fun i => by simpa [Fin.init] using congrFun hh i.castSucc,by simpa using congrFun hh (Fin.last n)⟩
      · rintro ⟨hh,hl⟩; funext i; exact Fin.lastCases (by simpa using hl) (fun l => by simpa [Fin.init] using congrFun hh l) i
    by_cases hx : (fun i => (x i).1) = Fin.init t <;>
      simp only [e,hx,true_and,false_and,if_false,if_true,sum_const_zero,zero_mul]
    rw [Fintype.sum_prod_type]
    simp only [P,massStep,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true,← mul_sum,
      fun t => (hQ n s (fun l => Sum.inl (x l).1) (fun l => (x l).2) (Sum.inl t)).2,mul_one]
