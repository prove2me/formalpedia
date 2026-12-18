-- Prove2me | solution 1 for CalibMechDesign.prefixTypeOccupation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:06:25.780063+00:00
-- url     : https://prove2.me/submissions/86a88145-dc39-4901-917e-50130a35925e

import Theorems.hex_6f.hex_7c.Thm_CalibMechDesign_truthfulPrefixMass
import Theorems.hex_1a.hex_b2.Thm_CalibMechDesign_prefixContinuationTest
open CalibMechDesign CalibMechDesign.PrefixOccupation Finset Classical Filter Topology

private theorem hitSnoc {X : Type*} {k n : ℕ} (e : k ≤ n) (h : Fin k → X) (x : Fin n → X) (y : X) :
    Hit h (Fin.snoc (α := fun _ : Fin (n+1) => X) x y) ↔ Hit h x := by
  have eq : take (e.trans (Nat.le_succ n)) (Fin.snoc (α := fun _ : Fin (n+1) => X) x y) = take e x :=
    funext fun l => Fin.snoc_castSucc (α := fun _ : Fin (n+1) => X) (p := x) (x := y) (i := l.castLE e)
  exact ⟨fun ⟨_,hh⟩ => ⟨e,eq.symm.trans hh⟩,fun ⟨_,hh⟩ => ⟨_,eq.trans hh⟩⟩

private theorem tailTest {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (P : (n : ℕ) → Ω → Word Θ A n → ℝ)
    (hP : ∀ n, (fun z : Ω × Word Θ A n => P n z.1 z.2) ∈ stdSimplex ℝ _)
    (hp : ∀ k n (e : k ≤ n) s (h : Word Θ A k), ∑ x, (if take e x = h then P n s x else 0) = P k s h)
    (k) (h : Word Θ A k) (g : A → Θ → Ω → ℝ) :
    Tendsto (fun T => test P h T g - (1/(T:ℝ))*∑ i : Fin T,
      ∑ s, ∑ x : Word Θ A i.val, ∑ y : Θ × A, P (i.val+1) s (Fin.snoc x y) *
        (if Hit h x then g y.2 y.1 s else 0)) atTop (𝓝 0) := by
  classical
  apply (prefixContinuationTest P hP hp k h g).congr
  intro T; congr 2; apply sum_congr rfl; intro i _
  by_cases e : k ≤ i.val
  · simp only [if_pos e]; apply sum_congr rfl; intro s _
    rw [← (Fin.snocEquiv (fun _ : Fin (i.val+1) => Θ × A)).sum_comp,Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    change (if Hit h (Fin.snoc (α := fun _ : Fin (i.val+1) => Θ × A) x y) then _ else _) = _
    have ey : (Fin.snocEquiv (fun _ : Fin (i.val+1) => Θ × A)) (y,x) = Fin.snoc x y := rfl
    simp only [ey,hitSnoc e,Fin.snoc_last,mul_ite,mul_zero]
  · have hn (x : Word Θ A i.val) : ¬Hit h x := fun hh => e hh.choose
    simp only [if_neg e,hn,if_false,mul_zero,sum_const_zero]

open CalibMechDesign.PlayTable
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
    (p : Belief Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (Q : Chance Ω Θ A) (hQ : ∀ n s m a j, Q n s m a j ∈ stdSimplex ℝ A) :
    let P := mass p.val f Q
    ∀ k (h : Word Θ A k) (t : Θ), Tendsto (fun T => ∑ s, ∑ a, marked P h T s t a) atTop
      (𝓝 ((∑ s, P k s h)*f t)) := by
  classical
  intro P k h t
  have hp := truthfulPrefixMass p.val p.property f hf Q hQ
  let g (_ : A) (j : Θ) (_ : Ω) : ℝ := if j = t then 1 else 0
  let stage i := ∑ s, ∑ x : Word Θ A i, ∑ y : Θ × A, P (i+1) s (Fin.snoc x y) *
        (if Hit h x then g y.2 y.1 s else 0)
  have he i (e : k ≤ i) : stage i = (∑ s, P k s h)*f t := by
    unfold stage; rw [sum_mul]; apply sum_congr rfl; intro s _
    have eqx (x : Word Θ A i) :
        (∑ y : Θ × A, P (i+1) s (Fin.snoc x y)*(if Hit h x then g y.2 y.1 s else 0)) =
          (if take e x = h then P i s x else 0) * f t := by
      have hh : Hit h x ↔ take e x = h := ⟨fun ⟨_,h⟩ => h,fun h => ⟨e,h⟩⟩
      by_cases b : take e x = h
      · simp only [hh,b,if_true,Fintype.sum_prod_type,P,massStep,g,mul_ite,mul_one,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true,← mul_sum,fun j => (hQ i s (fun l => Sum.inl (x l).1) (fun l => (x l).2) (Sum.inl j)).2,mul_one]
      · simp only [hh,b,if_false,mul_zero,zero_mul,sum_const_zero]
    simp only [eqx,← sum_mul]; rw [hp.2.1 k i e s h]
  have ht : Tendsto stage atTop (𝓝 ((∑ s, P k s h)*f t)) := tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun i e => (he i e).symm)
  have hav : Tendsto (fun T : ℕ => (1/(T:ℝ))*∑ i : Fin T, stage i.val) atTop (𝓝 ((∑ s, P k s h)*f t)) := by
    apply ht.cesaro.congr
    intro T; rw [Fin.sum_univ_eq_sum_range,one_div]
  have hl := (tailTest P hp.1 hp.2.1 k h g).add hav
  rw [zero_add] at hl
  apply hl.congr; intro T
  change test P h T g - _ + _ = _
  rw [sub_add_cancel]; unfold test
  simp only [g,mul_ite,mul_one,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true]
