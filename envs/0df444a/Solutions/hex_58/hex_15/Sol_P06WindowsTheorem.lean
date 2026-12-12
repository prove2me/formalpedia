-- Prove2me | solution 1 for P06WindowsTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-12T19:22:40.46503+00:00
-- url     : https://prove2.me/submissions/6302b683-806d-459b-86b5-5fcdc3d96691

import Definitions.hex_fc.hex_15.Def_P06Windows
namespace P06Windows

private def face (c : ℕ) : Pack :=
  [(c,c+7,c+14),(c,c+7,c+21),(c,c+14,c+21),(c+7,c+14,c+21)]

private def point (c : ℕ) (t : Tri) : ℕ := if t ∈ face c then 1 else 0
private def total (f : Tri → ℕ) (p : Pack) := (p.map f).sum
private def mark (c : ℕ) (p : Pack) := total (point c) p

private theorem present {p : Pack} {c : ℕ} (h : 0 < mark c p) :
    ∃ t ∈ p, t ∈ face c := by
  induction p with
  | nil => simp [mark,total] at h
  | cons a p ih =>
    by_cases ha : a ∈ face c
    · exact ⟨a,List.mem_cons_self,ha⟩
    · have e : mark c (a::p) = mark c p := by simp [mark,total,point,ha]
      rw [e] at h
      obtain ⟨v,hv,he⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ hv,he⟩

private def Active (c : ℕ) := c = 0 ∨ c = 1 ∨ c = 5 ∨ c = 6

private theorem cap_one {p : Pack} (hp : Legal p) {c : ℕ} (hc : Active c) : mark c p ≤ 1 := by
  have clash : ∀ a ∈ face c, ∀ b ∈ face c, ∃ e ∈ edges a, e ∈ edges b := by
    rcases hc with rfl|rfl|rfl|rfl <;> decide
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    have hd := List.nodup_append'.mp (show (edges a ++ p.flatMap edges).Nodup from hp.2)
    by_cases ha : a ∈ face c
    · have hz : mark c p = 0 := by
        by_contra! h
        obtain ⟨b,hb,he⟩ := present (Nat.pos_of_ne_zero h)
        obtain ⟨e,he,he'⟩ := clash a ha b he
        exact hd.2.2 he (List.mem_flatMap_of_mem hb he')
      change point c a + mark c p ≤ 1
      simp [point,ha,hz]
    · change point c a + mark c p ≤ 1
      rw [show point c a=0 by simp [point,ha],zero_add]
      exact ih ⟨fun t ht => hp.1 t (List.mem_cons_of_mem _ ht),hd.2.1⟩

private theorem extend_boundary {t : Tri} {p : Pack} (ht : t ∈ p) {c e : ℕ}
    (he : e ∈ boundary c [t]) : e ∈ boundary c p := by
  simp only [boundary,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_map,List.mem_filter] at he ⊢
  obtain ⟨z,⟨hz,eq⟩,rfl⟩ := he
  exact ⟨z,⟨List.mem_flatMap_of_mem ht hz,eq⟩,rfl⟩

private theorem compatible {a b : ℕ} {p q : Pack} (hp : Legal p) (hq : Legal q)
    (hab : (a=6 ∧ b=0) ∨ (a=5 ∧ b=0) ∨ (a=6 ∧ b=1)) (hf : Fits a b p q) :
    mark a p + mark b q ≤ 1 := by
  have ha := cap_one hp (c:=a) (by unfold Active; omega)
  have hb := cap_one hq (c:=b) (by unfold Active; omega)
  by_contra! h
  obtain ⟨s,hs,hs'⟩ := present (show 0 < mark a p by omega)
  obtain ⟨t,ht,ht'⟩ := present (show 0 < mark b q by omega)
  have caseCheck : ∀ u ∈ face a, ∀ v ∈ face b,
      ∃ e ∈ boundary a [u], e ∈ boundary b [v] := by
    clear hs' ht' hf ha hb h
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨e,he,he'⟩ := caseCheck s hs' t ht'
  exact hf e (extend_boundary hs he) (extend_boundary ht he')

/-- A single pool charges every matching edge, or one unit per pair of
    matching edges. Edge-disjointness makes its length a capacity proof. -/
private abbrev Pool := List ℕ × Bool
private def units (u : Pool) : ℕ := if u.2 then 2 else 1
private def cap (u : Pool) : ℕ := u.1.length / units u
private def fee (u : Pool) (t : Tri) : ℕ := ((edges t).filter u.1.contains).length / units u
private def price (U : List Pool) (t : Tri) := (U.map fun u => fee u t).sum

private theorem fee_bound (u : Pool) {p : Pack} (hp : Legal p) : total (fee u) p ≤ cap u := by
  have hu : 0 < units u := by unfold units; split <;> decide
  have h : ∀ l : Pack, total (fee u) l * units u ≤ ((l.flatMap edges).filter u.1.contains).length := by
    intro l
    induction l with
    | nil => simp [total]
    | cons t l ih =>
      change (fee u t + total (fee u) l) * units u ≤ _
      rw [Nat.add_mul,List.flatMap_cons,List.filter_append,List.length_append]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
  refine (Nat.le_div_iff_mul_le hu).mpr (Nat.le_trans (h p) ?_)
  apply (List.Nodup.filter _ hp.2).length_le_of_subset
  intro e he
  simpa using (List.mem_filter.mp he).2

private theorem total_plus (f g : Tri → ℕ) (p : Pack) :
    total (fun t => f t+g t) p = total f p + total g p := by
  induction p with
  | nil => rfl
  | cons t ts ih =>
    simp only [total,List.map_cons,List.sum_cons] at *
    omega

private theorem price_bound (U : List Pool) {p : Pack} (hp : Legal p) :
    total (price U) p ≤ (U.map cap).sum := by
  induction U with
  | nil =>
    have hz (l : Pack) : total (price []) l = 0 := by
      induction l with
      | nil => rfl
      | cons t l ih => change 0 + total (price []) l = 0; rw [ih]
    rw [hz]
    exact Nat.zero_le _
  | cons u us ih =>
    rw [show price (u::us) = fun t => fee u t + price us t by funext t; rfl,total_plus]
    exact Nat.add_le_add (fee_bound u hp) ih

/-- The twelve interior vertices have thirteen incident edges each. -/
private def stars : List Pool := [
  ([63,65,67,69,70,71,72,73,74,78,79,80,81],true),
  ([92,94,96,98,99,100,101,102,107,108,109,110,111],true),
  ([119,121,123,125,128,129,130,131,135,136,137,138,139],true),
  ([9,65,121,177,267,268,269,270,273,274,275,276,277],true),
  ([38,94,150,296,297,298,299,300,301,302,303,304,305],true),
  ([11,67,123,179,324,325,326,327,328,331,332,333,334],true),
  ([16,44,72,100,128,240,268,296,324,469,471,473,475],true),
  ([17,45,73,101,129,269,297,325,353,381,498,500,502],true),
  ([74,102,130,158,270,298,326,354,382,525,527,529,531],true),
  ([51,79,107,135,219,247,275,303,331,415,471,527,583],true),
  ([80,108,136,164,192,220,248,276,304,332,444,500,556],true),
  ([81,109,137,165,193,277,305,333,361,417,473,529,585],true)]
private def p06 : List Pool :=
  ([9,16,17,44,45,50,51,63,70,71,78,98,99,110,111,125,131,138,139,158,159,164,165,179,192,193,219,220,239,240,247,248,267,273,274,299,300,301,302,327,328,334,353,354,361,362,381,382,415,469,531,585],false) :: ([],false) :: stars

private def p01 : List Pool :=
  ([9,16,17,44,45,51,63,70,71,78,96,98,99,111,131,139,150,158,159,188,192,193,219,220,240,247,248,267,273,274,300,301,302,328,334,361,362,381,382,391,415,469,502,556],false) :: ([45,99,131,158,248,302,334,361],false) :: stars

private def p56 : List Pool :=
  ([16,17,21,38,50,51,70,78,92,98,110,111,125,131,138,139,158,164,165,179,192,193,210,219,220,239,240,267,273,299,300,301,327,328,334,353,354,361,381,382,444,498,531,585],false) :: ([51,78,110,164,240,267,299,353],false) :: stars


private def Cover (U : List Pool) (a b c d : ℕ) : Prop :=
  (U.map cap).sum ≤ 124 ∧ ∀ t ∈ menu,
   3 ≤ price U t + 2*(point c t + point d t) + 3*(point a t + point b t)

private theorem cover_bound {U : List Pool} {a b c d : ℕ} (cv : Cover U a b c d)
    (hc : Active c) (hd : Active d) {p : Pack} (hp : Legal p) :
    p.length ≤ 42 + mark a p + mark b p := by
  have h (l : Pack) (hl : ∀ t ∈ l, t ∈ menu) :
      3*l.length ≤ total (price U) l + 2*(mark c l + mark d l) + 3*(mark a l + mark b l) := by
    induction l with
    | nil => simp
    | cons t l ih =>
      have e := cv.2 t (hl t List.mem_cons_self)
      have f := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi))
      simp only [mark,total,List.map_cons,List.sum_cons,List.length_cons] at f ⊢
      omega
  have := h p hp.1
  have hu := Nat.le_trans (price_bound U hp) cv.1
  have ha := cap_one hp hc
  have hb := cap_one hp hd
  omega

set_option maxRecDepth 4096 in
private theorem ends : Cover p06 0 6 1 5 := by unfold Cover; decide +kernel
set_option maxRecDepth 4096 in
private theorem first : Cover p01 0 1 5 6 := by unfold Cover; decide +kernel
set_option maxRecDepth 4096 in
private theorem last : Cover p56 5 6 0 1 := by unfold Cover; decide +kernel

private theorem telescoping {n v : ℕ} {p q : Pack} (hp : Legal p) (h : Chain n p q v) :
    Legal q ∧ v + mark 6 p ≤ 43*n + mark 6 q := by
  induction h with
  | nil => exact ⟨hp,by omega⟩
  | @step n k p q r h hr hf ih =>
    obtain ⟨hq,hs⟩ := ih hp
    have hz := compatible hq hr (.inl ⟨rfl,rfl⟩) hf
    have hw := cover_bound ends (.inr (.inl rfl)) (.inr (.inr (.inl rfl))) hr
    exact ⟨hr,by omega⟩

private def lead : Pack :=
  [(0,9,15),(1,14,23),(0,13,17),(0,11,16),(3,14,27),(2,7,14),(0,7,21),(1,12,17),(3,15,26),(8,16,21),(1,10,16),(2,13,18),(4,16,27),(3,8,23),(4,13,19),(5,18,27),(4,7,23),(9,18,21),(8,15,24),(1,8,22),(2,15,22),(9,17,22),(10,19,22),(6,13,27),(6,11,26),(4,17,26),(11,19,24),(2,11,17),(2,9,24),(2,16,25),(9,16,23),(4,9,25),(4,11,18),(10,18,23),(5,10,24),(3,10,25),(3,17,24),(3,12,18),(5,12,25),(5,19,26),(6,20,25),(11,20,23),(6,7,24),(10,20,21)]

private def repeatable : Pack :=
  [(0,9,15),(1,14,23),(2,7,14),(0,11,16),(0,13,17),(3,14,27),(1,12,17),(3,15,26),(8,16,21),(1,10,16),(2,13,18),(4,16,27),(3,8,23),(4,13,19),(5,18,27),(4,7,23),(9,18,21),(8,15,24),(1,8,22),(2,15,22),(9,17,22),(10,19,22),(6,13,27),(6,11,26),(4,17,26),(11,19,24),(2,11,17),(2,9,24),(2,16,25),(9,16,23),(4,9,25),(4,11,18),(10,18,23),(5,10,24),(3,10,25),(3,17,24),(3,12,18),(5,12,25),(5,19,26),(6,20,25),(11,20,23),(6,7,24),(10,20,21)]

private def early : Pack :=
  [(0,9,21),(0,11,16),(0,13,17),(1,8,22),(1,10,16),(1,12,17),(1,14,23),(2,7,22),(2,9,15),(2,11,23),(2,13,18),(2,14,25),(2,17,24),(3,8,23),(3,10,17),(3,12,18),(3,14,27),(3,15,26),(3,16,25),(4,7,23),(4,9,18),(4,11,24),(4,13,19),(4,16,27),(4,17,26),(5,10,25),(5,18,27),(5,19,24),(6,7,24),(6,9,25),(6,11,20),(7,14,21),(8,15,24),(8,16,21),(9,16,23),(9,17,22),(10,18,23),(10,19,22),(10,20,21),(11,18,25),(11,19,26),(12,20,25)]

private def late : Pack :=
  [(0,7,21),(0,9,15),(0,11,16),(0,13,17),(1,8,22),(1,10,16),(1,12,17),(1,14,23),(2,7,14),(2,9,24),(2,11,17),(2,13,18),(2,15,22),(2,16,25),(3,8,23),(3,10,25),(3,12,18),(3,14,27),(3,15,26),(3,17,24),(4,7,23),(4,9,25),(4,11,24),(4,13,19),(4,16,27),(4,17,26),(5,10,24),(5,12,25),(5,18,27),(5,19,26),(6,7,24),(6,11,26),(6,13,27),(6,20,25),(8,15,24),(8,16,21),(9,16,23),(9,17,22),(9,18,21),(10,18,23),(10,19,22),(10,20,21),(11,18,25),(11,20,23)]


set_option maxRecDepth 4096 in
private theorem witnesses :
    Legal early ∧ Legal late ∧ Fits 5 0 early late ∧ Fits 6 1 early late ∧
    Legal lead ∧ Legal repeatable ∧ Fits 6 0 lead repeatable ∧ Fits 6 0 repeatable repeatable := by
  unfold Legal Fits
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> decide +kernel

private theorem repeat_chain {p q : Pack} {n v : ℕ} (h : Chain n p q v)
    (hf : Fits 6 0 q repeatable) (k : ℕ) :
    Chain (n+k+1) p repeatable (v+43*(k+1)) := by
  have ⟨_,_,_,_,_,hr,_,hh⟩ := witnesses
  induction k with
  | zero => simpa using (show Chain (n+1) p repeatable (v+43) from Chain.step h hr hf)
  | succ k ih =>
    have := Chain.step ih hr hh
    rw [show repeatable.length = 43 by decide] at this
    convert this using 1 <;> omega

end P06Windows
open P06Windows

theorem solution : P06Windows.Spectrum := by
  obtain ⟨he,hl,h50,h61,hf,hc,hfc,hcc⟩ := witnesses
  refine ⟨⟨⟨early,late,he,hl,h50,h61,by decide⟩,?_⟩,?_,?_⟩
  · rintro v ⟨p,q,hp,hq,h0,h1,rfl⟩
    have h := cover_bound last (.inl rfl) (.inr (.inl rfl)) hp
    have g := cover_bound first (.inr (.inr (.inl rfl))) (.inr (.inr (.inr rfl))) hq
    have s := compatible hp hq (.inr (.inl ⟨rfl,rfl⟩)) h0
    have t := compatible hp hq (.inr (.inr ⟨rfl,rfl⟩)) h1
    omega
  · intro n hn
    constructor
    · have h : Chain 1 [] lead 44 := Chain.step (Chain.nil []) hf (by simp [Fits,boundary])
      by_cases he : n=1
      · subst n; exact ⟨lead,h⟩
      · refine ⟨repeatable,?_⟩
        convert repeat_chain h hfc (n-2) using 1 <;> omega
    · rintro v ⟨q,h⟩
      obtain ⟨hq,hs⟩ := telescoping (by simp [Legal]) h
      have := cap_one hq (c:=6) (.inr (.inr (.inr rfl)))
      omega
  · intro n hn
    constructor
    · refine ⟨repeatable,hc,?_⟩
      convert repeat_chain (Chain.nil repeatable) hcc (n-1) using 1 <;> omega
    · rintro v ⟨q,hq,h⟩
      have := (telescoping hq h).2
      omega
