-- Prove2me | solution 1 for CityIndiff.composition
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:20:04.88049+00:00
-- url     : https://prove2.me/submissions/a60f2521-9f85-420f-a560-c621f4f0b85b

import Mathlib
import Definitions.hex_36.hex_bf.Def_CityIndiff

namespace CityIndiff
namespace Sol

/-! ## Averages -/

noncomputable def avg {X : Type*} [Fintype X] (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem prob_eq_avg {X : Type*} [Fintype X] (E : X → Prop) [DecidablePred E] :
    prob E = avg (fun x => if E x then (1:ℝ) else 0) := by
  classical
  unfold prob avg
  congr 1
  rw [Finset.sum_boole]
  congr 2
  ext; simp

theorem avg_prod {X Y : Type*} [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x, y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, ← Finset.sum_div, Nat.cast_mul, div_div,
    mul_comm (Fintype.card Y : ℝ)]

theorem avg_comm {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → ℝ) :
    avg (fun x => avg (fun y => f x y)) = avg (fun y => avg (fun x => f x y)) := by
  unfold avg
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_comm, div_div, div_div, mul_comm]

theorem avg_sub {X : Type*} [Fintype X] (f g : X → ℝ) :
    avg f - avg g = avg (fun x => f x - g x) := by
  unfold avg; rw [Finset.sum_sub_distrib, sub_div]

theorem abs_avg_le {X : Type*} [Fintype X] (f : X → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, |f x| ≤ ε) : |avg f| ≤ ε := by
  unfold avg
  rcases Nat.eq_zero_or_pos (Fintype.card X) with h0 | hpos
  · simp [h0, hε]
  · have hc : (0:ℝ) < Fintype.card X := by exact_mod_cast hpos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    calc |∑ x, f x| ≤ ∑ x, |f x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x : X, ε := Finset.sum_le_sum (fun x _ => h x)
      _ = ε * Fintype.card X := by simp [mul_comm]

theorem prob_congr_equiv {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (E : Y → Prop) :
    prob (fun x => E (e x)) = prob E := by
  classical
  unfold prob
  rw [Fintype.card_congr e]
  congr 2
  exact_mod_cast (Finset.card_equiv e (by intro x; simp)).trans rfl

theorem prob_nonneg {X : Type*} [Fintype X] (E : X → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

/-! ## Oracle programs -/

namespace OC
open OComp

variable {Q R α β γ : Type}

@[simp] theorem bind_ret (a : α) (g : α → OComp Q R β) : (OComp.ret a).bind g = g a := rfl
@[simp] theorem bind_query (q : Q) (k : R → OComp Q R α) (g : α → OComp Q R β) :
    (OComp.query q k).bind g = .query q (fun r => (k r).bind g) := rfl

theorem eval_bind (O : Q → R) (A : OComp Q R α) (g : α → OComp Q R β) :
    (A.bind g).eval O = (g (A.eval O)).eval O := by
  induction A with
  | ret a => rfl
  | query q k ih => exact ih (O q)

theorem eval_map (O : Q → R) (A : OComp Q R α) (g : α → β) :
    (A.map g).eval O = g (A.eval O) := by
  unfold OComp.map; rw [eval_bind]; rfl

theorem bind_assoc (A : OComp Q R α) (f : α → OComp Q R β) (g : β → OComp Q R γ) :
    (A.bind f).bind g = A.bind (fun a => (f a).bind g) := by
  induction A with
  | ret a => rfl
  | query q k ih => simp only [bind_query, ih]

theorem sim_bind {Q' R' S : Type} (h : S → Q → OComp Q' R' (R × S)) (A : OComp Q R α)
    (g : α → OComp Q R β) (s : S) :
    (A.bind g).sim h s = (A.sim h s).bind (fun p => (g p.1).sim h p.2) := by
  induction A generalizing s with
  | ret a => simp [OComp.sim]
  | query q k ih =>
    simp only [bind_query, OComp.sim, bind_assoc, ih]

theorem costLE_mono (c : Q → ℕ) (A : OComp Q R α) {n m : ℕ} (h : A.costLE c n) (hnm : n ≤ m) :
    A.costLE c m := by
  induction A generalizing n m with
  | ret a => trivial
  | query q k ih =>
    obtain ⟨h1, h2⟩ := h
    exact ⟨le_trans h1 hnm, fun r => ih r (h2 r) (Nat.sub_le_sub_right hnm _)⟩

theorem costLE_bind (c : Q → ℕ) (A : OComp Q R α) (g : α → OComp Q R β) {n m : ℕ}
    (hA : A.costLE c n) (hg : ∀ a, (g a).costLE c m) : (A.bind g).costLE c (n + m) := by
  induction A generalizing n with
  | ret a => exact costLE_mono c _ (hg a) (Nat.le_add_left _ _)
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hA
    refine ⟨le_trans h1 (Nat.le_add_right _ _), fun r => ?_⟩
    have := ih r (h2 r)
    rwa [Nat.sub_add_comm h1]

theorem costLE_map (c : Q → ℕ) (A : OComp Q R α) (g : α → β) {n : ℕ}
    (hA : A.costLE c n) : (A.map g).costLE c n := by
  have := costLE_bind c A (fun a => OComp.ret (g a)) (m := 0) hA (fun _ => trivial)
  simpa [OComp.map] using this

end OC

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

variable {X Y M Z GQ GR : Type}

/-- The distinguisher obtained by running the game with the adversary inlined. -/
def toD (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (ωa : A.Ω) :
    OComp (M ⊕ GQ) (Z ⊕ GR) Bool → A.St → Dist X Y M Z
  | .ret b, _ => .ret b
  | .query (.inl m) k, st => .query (.inl m) (fun r => match r with
      | .inl z => toD A ωa (k (.inl z)) st
      | .inr _ => .ret false)
  | .query (.inr g) k, st => (A.step ωa st g).bind (fun p => toD A ωa (k (.inr p.1)) p.2)

theorem toD_cost (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (ωa : A.Ω) (cost : M ⊕ X → ℕ) (nA : ℕ)
    (hA : ∀ ω st g, (A.step ω st g).costLE cost nA) (P : OComp (M ⊕ GQ) (Z ⊕ GR) Bool) (N : ℕ)
    (hP : P.costLE (Sum.elim (fun m => cost (.inl m)) (fun _ => nA)) N) (st : A.St) :
    (toD A ωa P st).costLE cost N := by
  induction P generalizing N st with
  | ret b => trivial
  | query q k ih =>
    obtain ⟨h1, h2⟩ := hP
    cases q with
    | inl m =>
      simp only [toD]
      refine ⟨h1, fun r => ?_⟩
      cases r with
      | inl z => exact ih _ _ (h2 _) _
      | inr _ => trivial
    | inr g =>
      have h1' : nA ≤ N := h1
      have := OC.costLE_bind cost (A.step ωa st g) (fun p => toD A ωa (k (.inr p.1)) p.2)
        (n := nA) (m := N - nA) (hA _ _ _) (fun p => ih _ _ (h2 _) _)
      rw [Nat.add_sub_cancel' h1'] at this
      exact this

theorem toD_real (C : M → OComp X Y Z) (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (ωa : A.Ω)
    (f : X → Y) (P : OComp (M ⊕ GQ) (Z ⊕ GR) Bool) (st : A.St) :
    (toD A ωa P st).eval (realO C f) =
      (P.runS (fun st q => match q with
        | .inl m => (.inl ((C m).eval f), st)
        | .inr g => ((.inr ((A.step ωa st g).eval (realO C f)).1),
            ((A.step ωa st g).eval (realO C f)).2)) st).1 := by
  induction P generalizing st with
  | ret b => rfl
  | query q k ih =>
    cases q with
    | inl m =>
      simp only [toD, OComp.eval, realO, OComp.runS]
      exact ih _ _
    | inr g =>
      simp only [toD, OC.eval_bind, OComp.runS]
      exact ih _ _

theorem toD_ideal (S : Sim X Y M Z) (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (ωa : A.Ω) (ωs : S.Ω)
    (F : M → Z) (P : OComp (M ⊕ GQ) (Z ⊕ GR) Bool) (sta : A.St) (sts : S.St) :
    (((toD A ωa P sta).sim (simH S ωs) sts).eval F).1 =
      (P.runS (fun st q => match q with
        | .inl m => (.inl (F m), st)
        | .inr g => (.inr (((simAdv S A).step (ωa, ωs) st g).eval F).1,
            (((simAdv S A).step (ωa, ωs) st g).eval F).2)) (sta, sts)).1 := by
  induction P generalizing sta sts with
  | ret b => rfl
  | query q k ih =>
    cases q with
    | inl m =>
      simp only [toD, OComp.sim, simH, OC.bind_query, OC.bind_ret, OComp.eval, OComp.runS]
      exact ih _ _ _
    | inr g =>
      have hs : ((simAdv S A).step (ωa, ωs) (sta, sts) g).eval F =
          ((((A.step ωa sta g).sim (simH S ωs) sts).eval F).1.1,
            ((((A.step ωa sta g).sim (simH S ωs) sts).eval F).1.2,
              (((A.step ωa sta g).sim (simH S ωs) sts).eval F).2)) := by
        simp only [simAdv, OC.eval_map]
      simp only [toD, OC.sim_bind, OC.eval_bind, OComp.runS]
      rw [hs]
      exact ih _ _ _

theorem prob_prod_avg {α β : Type*} [Fintype α] [Fintype β] (E : α → β → Prop) :
    prob (fun p : α × β => E p.1 p.2) = avg (fun b => prob (fun a => E a b)) := by
  classical
  rw [prob_eq_avg, avg_prod, avg_comm]
  congr 1; ext b; rw [prob_eq_avg]

theorem sol_composition [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]
    (C : M → OComp X Y Z) (S : Sim X Y M Z) (cost : M ⊕ X → ℕ) (N : ℕ) (ε : ℝ)
    (hind : ∀ D : Dist X Y M Z, D.costLE cost N → advIndiff C S D ≤ ε)
    (G : Game M Z GQ GR) (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (nA : ℕ)
    (hA : ∀ ω st g, (A.step ω st g).costLE cost nA)
    (hG : ∀ ω, (G.run ω).costLE (Sum.elim (fun m => cost (.inl m)) (fun _ => nA)) N) :
    |probRealGame C G A - probIdealGame G (simAdv S A)| ≤ ε := by
  have hε : 0 ≤ ε := le_trans (abs_nonneg _) (hind (.ret true) trivial)
  let D : G.Ω × A.Ω → Dist X Y M Z := fun b => toD A b.2 (G.run b.1) A.init
  have hreal : probRealGame C G A = avg (fun b : G.Ω × A.Ω =>
      prob (fun f : X → Y => realOut C (D b) f = true)) := by
    unfold probRealGame
    rw [← prob_prod_avg (fun (f : X → Y) (b : G.Ω × A.Ω) => realOut C (D b) f = true)]
    congr 1; ext p
    simp only [D, realOut, toD_real]; rfl
  have hideal : probIdealGame G (simAdv S A) = avg (fun b : G.Ω × A.Ω =>
      prob (fun p : (M → Z) × S.Ω => idealOut S (D b) p.1 p.2 = true)) := by
    unfold probIdealGame
    rw [← prob_prod_avg (fun (p : (M → Z) × S.Ω) (b : G.Ω × A.Ω) =>
      idealOut S (D b) p.1 p.2 = true)]
    let e : ((M → Z) × S.Ω) × (G.Ω × A.Ω) ≃ (M → Z) × G.Ω × (simAdv S A).Ω :=
      { toFun := fun x => (x.1.1, x.2.1, (x.2.2, x.1.2))
        invFun := fun y => ((y.1, y.2.2.2), (y.2.1, y.2.2.1))
        left_inv := fun x => rfl
        right_inv := fun y => rfl }
    rw [← prob_congr_equiv e]
    congr 1; ext x
    simp only [D, idealOut, toD_ideal, e]; rfl
  rw [hreal, hideal, avg_sub]
  apply abs_avg_le _ _ hε
  intro b
  exact hind (D b) (toD_cost A b.2 cost nA hA _ N (hG _) _)

end Sol
end CityIndiff

open CityIndiff

theorem solution {X Y M Z GQ GR : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]
    (C : M → OComp X Y Z) (S : Sim X Y M Z) (cost : M ⊕ X → ℕ) (N : ℕ) (ε : ℝ)
    (hind : ∀ D : Dist X Y M Z, D.costLE cost N → advIndiff C S D ≤ ε)
    (G : Game M Z GQ GR) (A : GAdv (M ⊕ X) (Z ⊕ Y) GQ GR) (nA : ℕ)
    (hA : ∀ ω st g, (A.step ω st g).costLE cost nA)
    (hG : ∀ ω, (G.run ω).costLE (Sum.elim (fun m => cost (.inl m)) (fun _ => nA)) N) :
    |probRealGame C G A - probIdealGame G (simAdv S A)| ≤ ε := by
  apply CityIndiff.Sol.sol_composition <;> assumption
