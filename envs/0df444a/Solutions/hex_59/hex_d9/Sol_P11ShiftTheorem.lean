-- Prove2me | solution 1 for P11ShiftTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-16T00:19:16.190305+00:00
-- url     : https://prove2.me/submissions/8f12b841-09c8-4181-9673-8af87e78734b

module
public import Definitions.hex_8e.hex_c1.Def_P11ShiftResult
public import Mathlib.Tactic.Linarith
@[expose] public section
set_option Elab.async false
namespace BitClosure
open Finset
variable {n s : ℕ} {g : Dag n s} {v : Exp n → V s}

private theorem digits (b : Lane n) (e : Exp n) :
    low (push b e) = b ∧ high (push b e) = e := by
  constructor
  · funext i;apply Fin.ext;dsimp [low,push]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (b i).isLt]
  · funext i;unfold high push
    rw [Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (b i).isLt,zero_add]

private theorem zeroPush (b : Lane n) (e : Exp n) : push b e = 0 ↔ b=0 ∧ e=0 := by
  constructor
  · intro h
    have u := (digits b e).1.symm.trans (congrArg low h)
    have z := (digits b e).2.symm.trans (congrArg high h)
    exact ⟨u,z.trans (by funext i; simp [high])⟩
  · rintro ⟨rfl,rfl⟩;funext i;simp [push]

private theorem reads (top : Topological g) (sem : Semantics g v) (b : Lane n) (e : Exp n) :
    T g b (v e) = v (push b e) := by
  suffices ok : ∀ t (j : Fin s), j.val < t → row g b t j (v e) = v (push b e) j by
    funext j;exact ok s j j.isLt
  intro t;induction t with
  | zero => intro j h;omega
  | succ t ih =>
    intro j hj
    have d := top j
    have eq := sem (push b e) j
    rw [row,eq]
    cases u : g j with
    | constant c =>
      have h := sem e j;rw [u] at h
      by_cases z : b=0 <;> simp [z,zeroPush,h]
    | plus i l =>
      rw [u] at d
      change i < j ∧ l < j at d
      simp only [LinearMap.add_apply,ih i (by omega),ih l (by omega)]
    | shift a i =>
      simp only [(digits b e).1,(digits b e).2];split <;> rfl

private theorem absent (g : Dag n s) (b : Lane n) (h : b ∉ labels g) : T g b = 0 := by
  have z : b ≠ 0 := fun e => h (by simp [e,labels])
  suffices none : ∀ t j, row g b t j = 0 by
    apply LinearMap.ext;intro x;funext j
    change row g b s j x=0;rw [none];rfl
  intro t;induction t with
  | zero => intro;simp [row]
  | succ t ih =>
    intro j;rw [row];cases u : g j with
    | constant _ => simp [z]
    | plus a i => simp [ih]
    | shift a i =>
      have ne : b ≠ a := by
        rintro rfl;apply h;exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,by simp [u,tag]⟩)
      simp [ne]

private theorem saturation (g : Dag n s) (w : V s) :
    next g (level g w s) = level g w s := by
  by_contra ne
  have jump (i) (hi : i≤s) : level g w i < level g w (i+1) := by
    have le : level g w i ≤ level g w (i+1) := by rw [level,next];exact le_sup_left
    refine lt_of_le_of_ne le ?_
    intro eq
    have same : ∀ k, i ≤ k → level g w k = level g w (k+1) := by
      intro k hk;induction hk with
      | refl => exact eq
      | @step j _ ih => exact congrArg (next g) ih
    exact ne (same s hi).symm
  have big : ∀ k, k≤s+1 → k ≤ Module.finrank F (level g w k) := by
    intro k;induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      intro hk;exact lt_of_le_of_lt (ih (by omega)) (Submodule.finrank_lt_finrank_of_lt (jump k (by omega)))
  have h := (big (s+1) le_rfl).trans (level g w (s+1)).finrank_le
  simp [V] at h

private theorem contained (top : Topological g) (sem : Semantics g v) (i : ℕ) :
    level g (v 0) i ≤ Submodule.span F (Set.range v) := by
  induction i with
  | zero =>
    rw [level];apply Submodule.span_le.mpr
    rintro _ rfl;exact Submodule.subset_span (Set.mem_range_self 0)
  | succ i ih =>
    rw [level,next];refine sup_le ih (Submodule.span_le.mpr ?_)
    rintro _ ⟨b,_,x,hx,rfl⟩
    have act : Submodule.span F (Set.range v) ≤ (Submodule.span F (Set.range v)).comap (T g b) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨e,rfl⟩;change T g b (v e) ∈ Submodule.span F (Set.range v)
      rw [reads top sem];exact Submodule.subset_span (Set.mem_range_self _)
    exact act (ih hx)

private theorem allCoeff (top : Topological g) (sem : Semantics g v) :
    ∀ e, v e ∈ level g (v 0) s := by
  have mono : Monotone (level g (v 0)) := monotone_nat_of_le_succ (fun i => by
    rw [level,next];exact le_sup_left)
  have base : v 0 ∈ level g (v 0) s := by
    apply mono (Nat.zero_le s);rw [level];exact Submodule.subset_span (Set.mem_singleton _)
  suffices ok : ∀ t (e : Exp n), (∀ i, e i < t+1) → v e ∈ level g (v 0) s by
    intro e;exact ok (univ.sup e) e (fun i => Nat.lt_succ_of_le (le_sup (mem_univ _)))
  intro t;induction t with
  | zero =>
    intro e h;have z : e = 0 := funext fun i => Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h i))
    rw [z];exact base
  | succ t ih =>
    intro e h
    have b : v (high e) ∈ level g (v 0) s := ih _ (fun i => by have := h i;unfold high;omega)
    have pushAll : push (low e) (high e) = e := by funext i;exact Nat.mod_add_div _ _
    have eq := reads top sem (low e) (high e)
    rw [pushAll] at eq;rw [←eq]
    by_cases z : low e ∈ labels g
    · rw [←saturation g (v 0)]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨low e,z,_,b,rfl⟩)
    · rw [absent g _ z,LinearMap.zero_apply];exact Submodule.zero_mem _

private theorem criterion : Criterion := by
  intro n s g v top sem
  have eq := le_antisymm (contained top sem s) (Submodule.span_le.mpr (by
    rintro _ ⟨e,rfl⟩;exact allCoeff top sem e))
  refine ⟨?_,reads top sem,absent g,eq,?_⟩
  · refine (card_insert_le ..).trans (Nat.add_le_add_right (card_image_le.trans ?_) _);simp
  · intro j;constructor
    · intro h y hy;rw [eq] at hy
      have z : Submodule.span F (Set.range v) ≤ LinearMap.ker (LinearMap.proj j : V s →ₗ[F] F) := by
        apply Submodule.span_le.mpr;rintro _ ⟨e,rfl⟩;exact h e
      exact z hy
    · intro h e;exact h _ (allCoeff top sem e)
end BitClosure

theorem solution : BitClosure.Criterion := by
  exact BitClosure.criterion
