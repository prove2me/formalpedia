-- Prove2me | solution 1 for DirKECC1549.Main.Supplement.sec5_2_fact_2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:02:57.860482+00:00
-- url     : https://prove2.me/submissions/f828d013-9d5c-4323-956e-fe14793f1414

import Mathlib
import Definitions.hex_66.hex_7d.Def_DirKECC1549_Main_Supplement_VertexConn

set_option autoImplicit false
open Finset DirKECC1549.Main.Supplement
open DirKECC1549.Main
private def Available {n m : ℕ} (D : Fin m → Fin n × Fin n) (P : Fin m → Prop) (x y : Fin n) := ∃ p, IsWalk D x p y ∧ ∀ e ∈ p, P e
private lemma av_nil {n m : ℕ} (D : Fin m → Fin n × Fin n) (P : Fin m → Prop) (x : Fin n) : Available D P x x := ⟨[],.nil _,by simp⟩
private lemma av_cons {n m : ℕ} {D : Fin m → Fin n × Fin n} {P : Fin m → Prop} (e : Fin m) (he : P e) {v : Fin n} (p : Available D P (D e).2 v) : Available D P (D e).1 v := by
  obtain ⟨l,w,h⟩ := p; exact ⟨e::l,.cons e l rfl w,by simpa using And.intro he h⟩
private lemma av_snoc {n m : ℕ} {D : Fin m → Fin n × Fin n} {P : Fin m → Prop} (e : Fin m) (he : P e) {x : Fin n} (p : Available D P x (D e).1) : Available D P x (D e).2 := by
  obtain ⟨l,w,h⟩ := p
  have append {a b : Fin n} {l : List (Fin m)} (ww : IsWalk D a l b) : b = (D e).1 → IsWalk D a (l++[e]) (D e).2 := by
    induction ww with
    | nil => intro eq; exact .cons _ _ eq.symm (.nil _)
    | cons f l eq w ih => intro last; exact .cons _ _ eq (ih last)
  refine ⟨l++[e],append w rfl,?_⟩; intro z hz; simp only [List.mem_append,List.mem_singleton] at hz; exact hz.elim (h z) (fun eq => eq ▸ he)
private lemma av_ind {n m : ℕ} {D : Fin m → Fin n × Fin n} {P : Fin m → Prop} {x y : Fin n} (p : Available D P x y) (Q : Fin n → Prop) (start : Q x) (step : ∀ e, P e → Q (D e).1 → Q (D e).2) : Q y := by
  obtain ⟨l,w,h⟩ := p; induction w with
  | nil => exact start
  | cons e l eq w ih => exact ih (step e (h e (by simp)) (eq ▸ start)) (fun a ha => h a (List.mem_cons_of_mem _ ha))
private def upperV {n : ℕ} (v : Fin n) : Fin (2*n) := ⟨n+v,by omega⟩
private lemma entry_eq {n : ℕ} (u v : Fin n) : entryV u = entryV v ↔ u=v := by constructor; exact fun e => Fin.ext (congrArg (Fin.val (n:=2*n)) e); exact congrArg _
private lemma upper_eq {n : ℕ} (u v : Fin n) : upperV u = upperV v ↔ u=v := by constructor; intro e; apply Fin.ext; have := congrArg Fin.val e; dsimp [upperV] at this; omega; exact congrArg _
private lemma upper_ne {n : ℕ} (u v : Fin n) : upperV u ≠ entryV v := by intro e; have := congrArg Fin.val e; dsimp [entryV,upperV] at this; omega
private lemma exit_as {n : ℕ} (C : Finset (Fin n)) (u : Fin n) : exitV C u = if u ∈ C then entryV u else upperV u := by rfl
private lemma split_at {n m k : ℕ} (G : Fin m → Fin n × Fin n) (C : Finset (Fin n)) (v : Fin n) : splitGraph k G C (splitEdge k m v) = if v ∈ C then (upperV v,upperV v) else (entryV v,upperV v) := by
  have h : ¬ k*m+v.val < k*m := by omega
  simp only [splitGraph,splitEdge,h,↓reduceDIte,Nat.add_sub_cancel_left,upperV]
private def copy_edge {m : ℕ} (n k : ℕ) (hk : 0 < k) (e : Fin m) : Fin (k*m+n) := ⟨k*e.val,by have := Nat.mul_lt_mul_of_pos_left e.isLt hk; omega⟩
private lemma copy_at {n m k : ℕ} (hk : 0 < k) (G : Fin m → Fin n × Fin n) (C : Finset (Fin n)) (e : Fin m) : splitGraph k G C (copy_edge n k hk e) = (exitV C (G e).1,entryV (G e).2) := by
  have h := Nat.mul_lt_mul_of_pos_left e.isLt hk; simp [splitGraph,copy_edge,h,hk]
private lemma split_mem {n m k : ℕ} (X : Finset (Fin n)) (v : Fin n) : splitEdge k m v ∈ X.image (splitEdge k m) ↔ v ∈ X := by
  apply Finset.mem_image.trans; constructor
  · rintro ⟨a,ha,e⟩; have := congrArg Fin.val e; simp [splitEdge] at this; simpa [Fin.ext this] using ha
  · intro h; exact ⟨v,h,rfl⟩
private lemma copy_allowed {n m k : ℕ} (hk : 0 < k) (X : Finset (Fin n)) (e : Fin m) : copy_edge n k hk e ∉ X.image (splitEdge k m) := by
  intro h; obtain ⟨v,_,eq⟩ := mem_image.mp h; have := congrArg Fin.val eq; dsimp [splitEdge,copy_edge] at this; have := Nat.mul_lt_mul_of_pos_left e.isLt hk; omega

theorem solution {n m : ℕ} (k : ℕ) (hk : 1 ≤ k) (G : Fin m → Fin n × Fin n)
    (C X : Finset (Fin n)) (hX : Disjoint X C) (x y : Fin n) (hx : x ∈ C) (hy : y ∈ C)
    (hxy : x ≠ y) :
    IsSeparator G X x y ↔
      IsEdgeCut (splitGraph k G C) (X.image (splitEdge k m)) (entryV x) (entryV y) := by
  classical
  have xc : x ∉ X := fun h => Finset.disjoint_left.mp hX h hx
  have yc : y ∉ X := fun h => Finset.disjoint_left.mp hX h hy
  let D := splitGraph k G C
  let P (e : Fin (k*m+n)) := e ∉ X.image (splitEdge k m)
  let R (v : Fin n) := Available G (fun e => (G e).1 ∉ X ∧ (G e).2 ∉ X) x v
  have lift : R y → Available D P (entryV x) (entryV y) := by
    intro r; apply av_ind r (fun v => Available D P (entryV x) (entryV v)) (av_nil _ _ _); intro e safe reached
    have atExit : Available D P (entryV x) (exitV C (G e).1) := by
      rw [exit_as]; split_ifs with cin
      · exact reached
      · have step := av_snoc (D:=D) (P:=P) (splitEdge k m (G e).1) (fun h => safe.1 ((split_mem X _).mp h)) (x:=entryV x)
        simpa [D,split_at,cin] using step (by simpa [D,split_at,cin] using reached)
    have step := av_snoc (D:=D) (P:=P) (copy_edge n k hk e) (copy_allowed hk X e) (x:=entryV x)
    simpa [D,copy_at] using step (by simpa [D,copy_at] using atExit)
  let Q (z : Fin (2*n)) := (∀ v, z=entryV v → v ∉ X → R v) ∧ (∀ v, z=exitV C v → v ∉ X ∧ R v)
  have entry (v : Fin n) (r : v ∉ X → R v) : Q (entryV v) := by
    refine ⟨fun w eq => (entry_eq _ _).mp eq ▸ r,?_⟩; intro w e; rw [exit_as] at e; split_ifs at e with c
    · subst_vars; have vw := (entry_eq _ _).mp e; subst w; have nx := fun h => Finset.disjoint_left.mp hX h c; exact ⟨nx,r nx⟩
    · exact False.elim (upper_ne _ _ e.symm)
  have project : Available D P (entryV x) (entryV y) → R y := by
    intro p; have start := entry x (fun _ => av_nil _ _ _)
    apply (av_ind p Q start ?_).1 y rfl yc
    intro e safe invariant; by_cases low : e.val < k*m
    · let a : Fin m := ⟨e.val/k,Nat.div_lt_of_lt_mul low⟩
      have pair : D e = (exitV C (G a).1,entryV (G a).2) := by simp [D,splitGraph,low,a]
      rw [pair] at invariant ⊢; obtain ⟨clean,reachable⟩ := invariant.2 _ rfl; apply entry; intro ny; exact av_snoc a ⟨clean,ny⟩ reachable
    · let v : Fin n := ⟨e.val-k*m,by omega⟩
      have ee : e = splitEdge k m v := by apply Fin.ext; dsimp [splitEdge,v]; omega
      rw [ee] at safe invariant ⊢; have nx : v ∉ X := fun h => safe ((split_mem X v).mpr h)
      change Q ((splitGraph k G C (splitEdge k m v)).1) at invariant
      change Q ((splitGraph k G C (splitEdge k m v)).2)
      rw [split_at] at invariant ⊢; split_ifs at invariant ⊢ with c
      · exact invariant
      · have rv := invariant.1 v rfl nx; refine ⟨fun w e => False.elim (upper_ne _ _ e),?_⟩; intro w e; rw [exit_as] at e; split_ifs at e
        · exact False.elim (upper_ne _ _ e)
        · exact (upper_eq _ _).mp e ▸ ⟨nx,rv⟩
  exact ⟨fun sep walk => sep.2.2.2 (project walk),fun cut => ⟨hxy,xc,yc,fun r => cut (lift r)⟩⟩
