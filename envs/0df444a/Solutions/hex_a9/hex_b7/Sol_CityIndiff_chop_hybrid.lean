-- Prove2me | solution 1 for CityIndiff.chop_hybrid
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:19:59.84803+00:00
-- url     : https://prove2.me/submissions/b05a722f-7870-49b0-9049-e252008ccd1f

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

/-! ## Resampling one coordinate of a uniform function -/

theorem avg_update {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (x : X)
    (h : (X → Y) → ℝ) :
    avg (fun p : (X → Y) × Y => h (Function.update p.1 x p.2)) = avg h := by
  let e : (X → Y) × Y ≃ (X → Y) × Y :=
    { toFun := fun p => (Function.update p.1 x p.2, p.1 x)
      invFun := fun p => (Function.update p.1 x p.2, p.1 x)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hs : ∑ p : (X → Y) × Y, h (Function.update p.1 x p.2) =
      ∑ p : (X → Y) × Y, h p.1 := by
    exact Fintype.sum_equiv e _ _ (fun p => rfl)
  unfold avg
  rw [hs, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fintype.card_prod, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Y) with h0 | hpos
  · have : Fintype.card (X → Y) = 0 := by
      rw [Fintype.card_eq_zero_iff]
      have : IsEmpty Y := Fintype.card_eq_zero_iff.mp h0
      exact ⟨fun f => isEmptyElim (f x)⟩
    simp [this]
  · have hc : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [mul_comm (Fintype.card (X → Y) : ℝ), mul_div_mul_left _ _ hc]

theorem avg_fresh {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] (x : X)
    (Ψ : Y → (X → Y) → ℝ) (hinv : ∀ y g y', Ψ y (Function.update g x y') = Ψ y g) :
    avg (fun g => Ψ (g x) g) = avg (fun y => avg (fun g => Ψ y g)) := by
  rw [← avg_update x (fun g => Ψ (g x) g)]
  simp only [Function.update_self, hinv]
  rw [avg_prod, avg_comm]

theorem avg_const {X : Type} [Fintype X] [Nonempty X] (c : ℝ) : avg (fun _ : X => c) = c := by
  unfold avg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-! ## Logs -/

section Log
variable {K V : Type} [DecidableEq K]

theorem logFind_append (L L2 : List (K × V)) (k : K) :
    logFind (L ++ L2) k = match logFind L k with
      | some y => some y
      | none => logFind L2 k := by
  induction L with
  | nil => rfl
  | cons e es ih =>
    simp only [List.cons_append, logFind]
    split_ifs <;> simp [ih]

theorem logFind_append_some {L : List (K × V)} {k : K} {y : V} (h : logFind L k = some y)
    (L2 : List (K × V)) : logFind (L ++ L2) k = some y := by
  rw [logFind_append, h]

theorem logFind_append_none {L : List (K × V)} {k : K} (h : logFind L k = none)
    (L2 : List (K × V)) : logFind (L ++ L2) k = logFind L2 k := by
  rw [logFind_append, h]

theorem logFind_single (x k : K) (y : V) :
    logFind [(x, y)] k = if x = k then some y else none := by
  simp [logFind]

end Log

/-! ## Generic lazily sampling simulators -/

variable {X Y M Z : Type} [DecidableEq X]

/-- The value of `g` overridden by a log. -/
def ov (L : List (X × Y)) (g : X → Y) (x : X) : Y := (logFind L x).getD (g x)

/-- A generic lazily answering simulator: log lookup; a query completing some message gets
`gz (F m) (ρ q)`; otherwise `ρ q`. -/
noncomputable def lazyStep (Comp : List (X × Y) → M → X → Prop) (gz : Z → Y → Y)
    (ρ : X → Y) (log : List (X × Y)) (q : X) : OComp M Z (Y × List (X × Y)) := by
  classical
  exact match logFind log q with
    | some y => .ret (y, log)
    | none =>
      if h : ∃ m, Comp log m q then
        .query (Classical.choose h) (fun z => .ret (gz z (ρ q), log ++ [(q, gz z (ρ q))]))
      else .ret (ρ q, log ++ [(q, ρ q)])

/-- Requirements on the completion predicate. -/
structure CompOK (Comp : List (X × Y) → M → X → Prop) : Prop where
  mono : ∀ L m q e, Comp L m q → logFind L e.1 = none → Comp (L ++ [e]) m q
  func : ∀ L m q q', Comp L m q → Comp L m q' → q = q'

/-- Messages already consumed by a log. -/
def Cons (Comp : List (X × Y) → M → X → Prop) (L : List (X × Y)) (m : M) : Prop :=
  ∃ q, (logFind L q).isSome ∧ Comp L m q

theorem cons_mono {Comp : List (X × Y) → M → X → Prop} (hC : CompOK Comp) {L : List (X × Y)}
    {e : X × Y} (he : logFind L e.1 = none) {m : M} (h : Cons Comp L m) :
    Cons Comp (L ++ [e]) m := by
  obtain ⟨q, hq, hc⟩ := h
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hq
  exact ⟨q, by rw [logFind_append_some hy]; rfl, hC.mono _ _ _ _ hc he⟩

theorem frame {Comp : List (X × Y) → M → X → Prop} (hC : CompOK Comp) (gz : Z → Y → Y)
    {α : Type} (P : OComp X Y α) (L : List (X × Y)) (F F' : M → Z) (ρ ρ' : X → Y)
    (hF : ∀ m, ¬ Cons Comp L m → F m = F' m) (hρ : ∀ x, logFind L x = none → ρ x = ρ' x) :
    (P.sim (lazyStep Comp gz ρ) L).eval F = (P.sim (lazyStep Comp gz ρ') L).eval F' := by
  classical
  induction P generalizing L with
  | ret a => rfl
  | query x k ih =>
    simp only [OComp.sim]
    rcases hL : logFind L x with _ | y
    · have hρx := hρ x hL
      have keep : ∀ y', (∀ m, ¬ Cons Comp (L ++ [(x, y')]) m → F m = F' m) ∧
          (∀ x', logFind (L ++ [(x, y')]) x' = none → ρ x' = ρ' x') := by
        intro y'
        refine ⟨fun m hm => hF m (fun hc => hm (cons_mono hC hL hc)), fun x' hx' => ?_⟩
        rcases hL' : logFind L x' with _ | w
        · exact hρ x' hL'
        · rw [logFind_append_some hL'] at hx'; cases hx'
      by_cases h : ∃ m, Comp L m x
      · have hm : F (Classical.choose h) = F' (Classical.choose h) := by
          apply hF
          rintro ⟨q, hq, hc⟩
          have := hC.func _ _ _ _ hc (Classical.choose_spec h)
          subst this
          rw [hL] at hq; cases hq
        simp only [lazyStep, hL, dif_pos h, OC.bind_query, OC.bind_ret, OComp.eval, hm, hρx]
        exact ih _ _ (keep _).1 (keep _).2
      · simp only [lazyStep, hL, dif_neg h, OC.bind_ret, hρx]
        exact ih _ _ (keep _).1 (keep _).2
    · simp only [lazyStep, hL, OC.bind_ret]
      exact ih _ _ hF hρ


section Main
variable [Fintype X] [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]

theorem pair_fresh_ρ (x : X) (Ψ : Y → (M → Z) × (X → Y) → ℝ)
    (hinv : ∀ y F ρ y', Ψ y (F, Function.update ρ x y') = Ψ y (F, ρ)) :
    avg (fun p : (M → Z) × (X → Y) => Ψ (p.2 x) p) = avg (fun y => avg (fun p => Ψ y p)) := by
  rw [avg_prod]
  simp only
  rw [show (fun F : M → Z => avg (fun ρ : X → Y => Ψ (ρ x) (F, ρ))) =
      (fun F => avg (fun y => avg (fun ρ => Ψ y (F, ρ)))) from
    funext fun F => avg_fresh x (fun y ρ => Ψ y (F, ρ)) (fun y g y' => hinv y F g y')]
  rw [avg_comm]
  congr 1; ext y; rw [avg_prod]

theorem pair_fresh_both (gz : Z → Y → Y)
    (hgz : ∀ ψ : Y → ℝ, avg (fun p : Z × Y => ψ (gz p.1 p.2)) = avg ψ)
    (m : M) (x : X) (Ψ : Y → (M → Z) × (X → Y) → ℝ)
    (hinvF : ∀ y F ρ z, Ψ y (Function.update F m z, ρ) = Ψ y (F, ρ))
    (hinvρ : ∀ y F ρ y', Ψ y (F, Function.update ρ x y') = Ψ y (F, ρ)) :
    avg (fun p : (M → Z) × (X → Y) => Ψ (gz (p.1 m) (p.2 x)) p) =
      avg (fun y => avg (fun p => Ψ y p)) := by
  rw [avg_prod]
  simp only
  -- resample ρ at x
  rw [show (fun F : M → Z => avg (fun ρ : X → Y => Ψ (gz (F m) (ρ x)) (F, ρ))) =
      (fun F => avg (fun y => avg (fun ρ => Ψ (gz (F m) y) (F, ρ)))) from
    funext fun F => avg_fresh x (fun y ρ => Ψ (gz (F m) y) (F, ρ))
      (fun y g y' => hinvρ _ F g y')]
  -- resample F at m
  rw [avg_fresh m (fun z F => avg (fun y => avg (fun ρ => Ψ (gz z y) (F, ρ))))
    (fun z F z' => by simp only [hinvF])]
  -- rearrange
  rw [avg_comm]
  have h1 : ∀ F : M → Z, avg (fun z : Z => avg (fun y : Y => avg (fun ρ : X → Y =>
      Ψ (gz z y) (F, ρ)))) = avg (fun ρ => avg (fun y => Ψ y (F, ρ))) := by
    intro F
    rw [show (fun z : Z => avg (fun y : Y => avg (fun ρ : X → Y => Ψ (gz z y) (F, ρ)))) =
        (fun z => avg (fun ρ => avg (fun y => Ψ (gz z y) (F, ρ)))) from
      funext fun z => avg_comm _]
    rw [avg_comm]
    congr 1; ext ρ
    rw [← avg_prod (fun p : Z × Y => Ψ (gz p.1 p.2) (F, ρ)), hgz (fun y => Ψ y (F, ρ))]
  simp only [h1]
  rw [show (fun F : M → Z => avg (fun ρ : X → Y => avg (fun y => Ψ y (F, ρ)))) =
      (fun F => avg (fun y => avg (fun ρ => Ψ y (F, ρ)))) from funext fun F => avg_comm _]
  rw [avg_comm]
  congr 1; ext y; rw [avg_prod]

theorem ov_snoc (L : List (X × Y)) (g : X → Y) (x : X) (y : Y) (hL : logFind L x = none) :
    ov (L ++ [(x, y)]) g = Function.update (ov L g) x y := by
  funext x'
  unfold ov
  rcases hx : logFind L x' with _ | w
  · rw [logFind_append_none hx, logFind_single]
    by_cases hxx : x = x'
    · subst hxx; simp
    · simp [hxx, Ne.symm hxx, hx]
  · rw [logFind_append_some hx]
    have : x' ≠ x := by rintro rfl; rw [hL] at hx; cases hx
    simp [this, hx]

omit [Fintype X] [Fintype Y] in
theorem ov_none (L : List (X × Y)) (g : X → Y) (x : X) (hL : logFind L x = none) :
    ov L g x = g x := by simp [ov, hL]

theorem ov_snoc_update (L : List (X × Y)) (g : X → Y) (x : X) (y y' : Y)
    (hL : logFind L x = none) :
    ov (L ++ [(x, y)]) (Function.update g x y') = ov (L ++ [(x, y)]) g := by
  rw [ov_snoc L _ x y hL, ov_snoc L _ x y hL]
  funext x'
  by_cases hxx : x' = x
  · subst hxx; simp
  · simp only [Function.update_of_ne hxx, ov]

theorem lazy_main [Nonempty Z] {Comp : List (X × Y) → M → X → Prop} (hC : CompOK Comp)
    (gz : Z → Y → Y) (hgz : ∀ ψ : Y → ℝ, avg (fun p : Z × Y => ψ (gz p.1 p.2)) = avg ψ)
    {α : Type} (φ : α → ℝ) (P : OComp X Y α) (L : List (X × Y)) :
    avg (fun g : X → Y => φ (P.eval (ov L g))) =
      avg (fun p : (M → Z) × (X → Y) =>
        φ (((P.sim (lazyStep Comp gz p.2) L).eval p.1).1)) := by
  classical
  induction P generalizing L with
  | ret a =>
    simp only [OComp.eval, OComp.sim]
    rw [avg_prod]
    exact (avg_const (X := M → Z) _).symm
  | query x k ih =>
    rcases hL : logFind L x with _ | y
    · -- fresh query
      have hlhs : avg (fun g : X → Y => φ ((OComp.query x k).eval (ov L g))) =
          avg (fun y => avg (fun g : X → Y => φ ((k y).eval (ov (L ++ [(x, y)]) g)))) := by
        rw [← avg_fresh x (fun y g => φ ((k y).eval (ov (L ++ [(x, y)]) g)))
          (fun y g y' => by simp only [ov_snoc_update L g x y y' hL])]
        congr 1; ext g
        simp only [OComp.eval, ov_none L g x hL]
        rw [ov_snoc L g x _ hL, ← ov_none L g x hL, Function.update_eq_self]
      rw [hlhs]
      simp only [ih]
      -- the hybrid side
      let Ψ : Y → (M → Z) × (X → Y) → ℝ := fun y p =>
        φ (((k y).sim (lazyStep Comp gz p.2) (L ++ [(x, y)])).eval p.1).1
      have hkeys : ∀ y x', logFind (L ++ [(x, y)]) x' = none → x' ≠ x := by
        intro y x' h hxx; subst hxx
        rw [logFind_append_none hL, logFind_single] at h; simp at h
      have hinvρ : ∀ y F ρ y', Ψ y (F, Function.update ρ x y') = Ψ y (F, ρ) := by
        intro y F ρ y'
        simp only [Ψ]
        rw [frame hC gz (k y) (L ++ [(x, y)]) F F (Function.update ρ x y') ρ (fun _ _ => rfl)
          (fun x' hx' => Function.update_of_ne (hkeys y x' hx') _ _)]
      by_cases h : ∃ m, Comp L m x
      · have hinvF : ∀ y F ρ z, Ψ y (Function.update F (Classical.choose h) z, ρ) =
            Ψ y (F, ρ) := by
          intro y F ρ z
          simp only [Ψ]
          rw [frame hC gz (k y) (L ++ [(x, y)]) (Function.update F (Classical.choose h) z) F ρ ρ
            (fun m hm => ?_) (fun _ _ => rfl)]
          apply Function.update_of_ne
          rintro rfl
          apply hm
          refine ⟨x, ?_, hC.mono _ _ _ _ (Classical.choose_spec h) hL⟩
          rw [logFind_append_none hL, logFind_single]; simp
        rw [← pair_fresh_both gz hgz (Classical.choose h) x Ψ hinvF hinvρ]
        congr 1; ext p
        simp only [Ψ, OComp.sim, lazyStep, hL, dif_pos h, OC.bind_query, OC.bind_ret,
          OComp.eval]
      · rw [← pair_fresh_ρ x Ψ hinvρ]
        congr 1; ext p
        simp only [Ψ, OComp.sim, lazyStep, hL, dif_neg h, OC.bind_ret]
    · -- logged query
      have : ∀ g, ov L g x = y := fun g => by simp [ov, hL]
      simp only [OComp.eval, this, OComp.sim, lazyStep, hL, OC.bind_ret]
      exact ih y L

end Main

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

variable {X Y M Z : Type}

/-- Inline the construction into the distinguisher. -/
def inlineC (C : M → OComp X Y Z) : Dist X Y M Z → OComp X Y Bool
  | .ret b => .ret b
  | .query (.inl m) k => (C m).bind (fun z => inlineC C (k (.inl z)))
  | .query (.inr x) k => .query x (fun y => inlineC C (k (.inr y)))

theorem inlineC_eval (C : M → OComp X Y Z) (D : Dist X Y M Z) (f : X → Y) :
    (inlineC C D).eval f = D.eval (realO C f) := by
  induction D with
  | ret b => rfl
  | query q k ih =>
    cases q with
    | inl m => simp only [inlineC, OC.eval_bind, OComp.eval, realO]; exact ih _
    | inr x => simp only [inlineC, OComp.eval, realO]; exact ih _

theorem inlineC_sim (C : M → OComp X Y Z) (S : Sim X Y M Z) (ω : S.Ω) (D : Dist X Y M Z)
    (s : S.St) : D.sim (hybH C S ω) s = (inlineC C D).sim (S.step ω) s := by
  induction D generalizing s with
  | ret b => rfl
  | query q k ih =>
    cases q with
    | inl m =>
      simp only [OComp.sim, hybH, inlineC, OC.sim_bind, OComp.map, OC.bind_assoc, OC.bind_ret]
      congr 1; funext p; exact ih _ _
    | inr x =>
      simp only [OComp.sim, hybH, inlineC, OComp.map, OC.bind_assoc, OC.bind_ret]
      congr 1; funext p; exact ih _ _

variable [DecidableEq X]

omit [DecidableEq X] in
theorem prob_eq_avg_bool {Ω : Type} [Fintype Ω] (E : Ω → Bool) :
    prob (fun ω => E ω = true) = avg (fun ω => (fun b : Bool => if b = true then (1:ℝ) else 0) (E ω)) :=
  prob_eq_avg _

theorem ov_nil (g : X → Y) : ov ([] : List (X × Y)) g = g := rfl

theorem hyb_generic [Fintype X] [Fintype Y] [Fintype M] [DecidableEq M] [Fintype Z]
    [Nonempty Z] {Comp : List (X × Y) → M → X → Prop} (hC : CompOK Comp)
    (gz : Z → Y → Y) (hgz : ∀ ψ : Y → ℝ, avg (fun p : Z × Y => ψ (gz p.1 p.2)) = avg ψ)
    (C : M → OComp X Y Z) (D : Dist X Y M Z) :
    prob (fun f : X → Y => realOut C D f = true) =
      prob (fun p : (M → Z) × (X → Y) =>
        (((inlineC C D).sim (lazyStep Comp gz p.2) []).eval p.1).1 = true) := by
  rw [prob_eq_avg_bool, prob_eq_avg_bool]
  have := lazy_main hC gz hgz (fun b : Bool => if b = true then (1:ℝ) else 0) (inlineC C D) []
  simp only [ov_nil, inlineC_eval] at this
  exact this

end Sol
end CityIndiff

namespace CityIndiff
namespace Sol

theorem avg_pair_snd {Z T : Type} [Fintype Z] [Fintype T] [Nonempty Z] (ψ : Z × T → ℝ) :
    avg (fun p : Z × (Z × T) => ψ (p.1, p.2.2)) = avg ψ := by
  rw [avg_prod (fun p : Z × (Z × T) => ψ (p.1, p.2.2)), avg_prod ψ]
  congr 1; funext z
  rw [avg_prod (fun y : Z × T => ψ (z, y.2))]
  simp only
  rw [avg_comm (fun (_ : Z) (t : T) => ψ (z, t))]
  congr 1; funext t
  exact avg_const (X := Z) (ψ (z, t))

theorem avg_pair_fst {Z : Type} [Fintype Z] [Nonempty Z] (ψ : Z → ℝ) :
    avg (fun p : Z × Z => ψ p.1) = avg ψ := by
  rw [avg_prod (fun p : Z × Z => ψ p.1)]
  congr 1; funext z
  exact avg_const (X := Z) (ψ z)

section MD
variable {S B M : Type} [DecidableEq S] [DecidableEq B]

theorem mdWalk_mono (L : List ((S × B) × S)) (e : (S × B) × S) (bs : List B) (s t : S)
    (h : mdWalk L bs s = some t) : mdWalk (L ++ [e]) bs s = some t := by
  induction bs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    simp only [mdWalk] at h ⊢
    rcases hL : logFind L (s, x) with _ | s'
    · rw [hL] at h; cases h
    · rw [hL] at h
      rw [logFind_append_some hL]
      exact ih _ h

theorem md_compOK (iv : S) (pad : M → List B) :
    CompOK (fun (log : List ((S × B) × S)) m q => MDCompletes log iv pad m q) where
  mono := fun L m q e h _ => ⟨mdWalk_mono L e _ _ _ h.1, h.2⟩
  func := fun L m q q' h h' => by
    have h1 := h.1.symm.trans h'.1
    have h2 := h.2.symm.trans h'.2
    exact Prod.ext (Option.some.inj h1) (Option.some.inj h2)

end MD

section Sponge
variable {A Cp M : Type} [AddCommGroup A] [Zero Cp] [DecidableEq A] [DecidableEq Cp]

omit [Zero Cp] in
theorem spongeWalk_mono (L : List ((A × Cp) × (A × Cp))) (e : (A × Cp) × (A × Cp)) (bs : List A)
    (s t : A × Cp) (h : spongeWalk L bs s = some t) : spongeWalk (L ++ [e]) bs s = some t := by
  induction bs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    simp only [spongeWalk] at h ⊢
    rcases hL : logFind L (s.1 + x, s.2) with _ | s'
    · rw [hL] at h; cases h
    · rw [hL] at h
      rw [logFind_append_some hL]
      exact ih _ h

theorem sponge_compOK (pad : M → List A) :
    CompOK (fun (log : List ((A × Cp) × (A × Cp))) m q => SpongeCompletes log pad m q) where
  mono := fun L m q e h _ => by
    obtain ⟨s', hw, x, hx, hq⟩ := h
    exact ⟨s', spongeWalk_mono L e _ _ _ hw, x, hx, hq⟩
  func := fun L m q q' h h' => by
    obtain ⟨s', hw, x, hx, hq⟩ := h
    obtain ⟨s'', hw', x', hx', hq'⟩ := h'
    have e1 : s' = s'' := Option.some.inj (hw.symm.trans hw')
    have e2 : x = x' := Option.some.inj (hx.symm.trans hx')
    subst e1 e2
    exact hq.symm.trans hq'

end Sponge

theorem chopSim_step {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] (iv : Z × T) (pad : M → List B)
    (ρ : (Z × T) × B → Z × T) :
    (chopSim iv pad).step ρ = lazyStep (fun log m q => MDCompletes log iv pad m q)
      (fun (z : Z) (y : Z × T) => (z, y.2)) ρ := by
  funext log q
  simp only [chopSim, lazyStep]
  rcases h : logFind log q with _ | y
  · simp only
  · rfl

theorem spongeSim_step {A Cp M : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Zero Cp] [Fintype Cp] [DecidableEq Cp] (pad : M → List A) (ρ : A × Cp → A × Cp) :
    (spongeSim (Cp := Cp) pad).step ρ = lazyStep (fun log m q => SpongeCompletes log pad m q)
      (fun (z : A) (y : A × Cp) => (z, y.2)) ρ := by
  funext log q
  simp only [spongeSim, lazyStep]
  rcases h : logFind log q with _ | y
  · simp only
  · rfl

theorem sol_md_hybrid {S B M : Type} [Fintype S] [DecidableEq S] [Fintype B]
    [DecidableEq B] [Fintype M] [DecidableEq M] (iv : S) (pad : M → List B)
    (D : Dist (S × B) S M S) :
    prob (fun f : S × B → S => realOut (mdC iv pad) D f = true) =
      prob (fun p : (M → S) × (mdSim iv pad).Ω =>
        hybOut (mdC iv pad) (mdSim iv pad) D p.1 p.2 = true) := by
  have : Nonempty S := ⟨iv⟩
  have h := hyb_generic (md_compOK iv pad) (fun z _ => z) (avg_pair_fst) (mdC iv pad) D
  rw [h]
  simp only [hybOut, inlineC_sim]
  rfl

theorem sol_chop_hybrid {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
    (iv : Z × T) (pad : M → List B) (D : Dist ((Z × T) × B) (Z × T) M Z) :
    prob (fun f : (Z × T) × B → Z × T => realOut (chopC iv pad) D f = true) =
      prob (fun p : (M → Z) × (chopSim iv pad).Ω =>
        hybOut (chopC iv pad) (chopSim iv pad) D p.1 p.2 = true) := by
  have : Nonempty Z := ⟨iv.1⟩
  have h := hyb_generic (md_compOK iv pad) (fun z y => (z, y.2)) (avg_pair_snd) (chopC iv pad) D
  rw [h]
  congr 1; funext p
  simp only [hybOut, inlineC_sim]
  rw [chopSim_step]
  rfl

theorem sol_sponge_hybrid {A Cp M : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Zero Cp] [Fintype Cp] [DecidableEq Cp] [Fintype M] [DecidableEq M]
    (pad : M → List A) (D : Dist (A × Cp) (A × Cp) M A) :
    prob (fun f : A × Cp → A × Cp => realOut (sponge pad) D f = true) =
      prob (fun p : (M → A) × (spongeSim (Cp := Cp) pad).Ω =>
        hybOut (sponge pad) (spongeSim pad) D p.1 p.2 = true) := by
  have h := hyb_generic (sponge_compOK (Cp := Cp) pad) (fun z y => (z, y.2)) (avg_pair_snd)
    (sponge pad) D
  rw [h]
  congr 1; funext p
  simp only [hybOut, inlineC_sim]
  rw [spongeSim_step]
  rfl

end Sol
end CityIndiff

open CityIndiff

theorem solution {Z T B M : Type} [Fintype Z] [DecidableEq Z] [Fintype T]
    [DecidableEq T] [Fintype B] [DecidableEq B] [Fintype M] [DecidableEq M]
    (iv : Z × T) (pad : M → List B) (D : Dist ((Z × T) × B) (Z × T) M Z) :
    prob (fun f : (Z × T) × B → Z × T => realOut (chopC iv pad) D f = true) =
      prob (fun p : (M → Z) × (chopSim iv pad).Ω =>
        hybOut (chopC iv pad) (chopSim iv pad) D p.1 p.2 = true) := by
  apply CityIndiff.Sol.sol_chop_hybrid <;> assumption
