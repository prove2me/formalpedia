-- Prove2me | solution 1 for DynApproxIdx.Main.recompression_edit_locality
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:03:22.161647+00:00
-- url     : https://prove2.me/submissions/6aceee75-c09c-4b38-bdd1-532e39706cf2

import Definitions.hex_1d.hex_06.Def_DynApproxIdx_Main_ParseEditLocality

open DynApproxIdx.Main

private abbrev W := List ParseSymbol
private def boundary (ok : ParseSymbol → ParseSymbol → Prop) (a b : W) :=
  ∀ x∈a.getLast?,∀ y∈b.head?,ok x y

private theorem shortened {ok : ParseSymbol → ParseSymbol → Prop} {x : ParseSymbol}
    {a b : W} (h : boundary ok (x::a) b) : boundary ok a b := by
  cases a with
  | nil => simp [boundary]
  | cons y ys => simpa [boundary] using h

private theorem leading (x : ParseSymbol) (s : W) :
    ∃ n rest, x::s=List.replicate (n+1) x ++ rest ∧ ∀ y∈rest.head?,y≠x := by
  induction s with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons y ys ih =>
    by_cases h : y=x
    · subst y
      obtain ⟨n,t,eq,edge⟩ := ih
      exact ⟨n+1,t,by rw [List.replicate_succ (n := n+1),List.cons_append,←eq],edge⟩
    · exact ⟨0,y::ys,rfl,by simpa using h⟩

private theorem rows_cons (x : ParseSymbol) (s : W) :
    ∃ n r, parseRuns (x::s)=(x,n+1)::r := by
  cases h : parseRuns s with
  | nil => exact ⟨0,[],by simp [parseRuns,h]⟩
  | cons p r =>
    obtain ⟨y,n⟩ := p
    by_cases eq : x=y
    · exact ⟨n,r,by simp [parseRuns,h,eq]⟩
    · exact ⟨0,(y,n)::r,by simp [parseRuns,h,eq]⟩

private theorem elem_rows (x : ParseSymbol) (s : W) {y n r}
    (eq : parseRuns s = (y,n)::r) :
    parseRuns (x::s) = if x=y then (x,n+1)::r else (x,1)::(y,n)::r := by
  rw [parseRuns,eq]

private theorem stable_rows (p s : W) (h : boundary (· ≠ ·) p s) :
    parseRuns (p++s)=parseRuns p ++ parseRuns s := by
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases s with
      | nil => rfl
      | cons y ys =>
        obtain ⟨n,r,eq⟩ := rows_cons y ys
        have hn : x≠y := h x (by simp) y (by simp)
        change parseRuns (x::y::ys) = (x,1)::parseRuns (y::ys)
        rw [elem_rows x _ eq,if_neg hn,eq]
    | cons y ys =>
      have recEq := ih (shortened h)
      obtain ⟨n,r,eq⟩ := rows_cons y ys
      rw [eq] at recEq
      rw [List.cons_append,elem_rows x _ recEq,elem_rows x _ eq]
      by_cases hn : x=y <;> simp [hn]

private theorem stable_run (p s : W) (h : boundary (· ≠ ·) p s) :
    runLevel (p++s)=runLevel p ++ runLevel s := by simp [runLevel,stable_rows p s h]

private theorem rows_length (x : ParseSymbol) (s : W) :
    (parseRuns (x::s)).length = (parseRuns s).length + (if s.head?=some x then 0 else 1) := by
  cases s with
  | nil => simp [parseRuns]
  | cons y ys =>
    obtain ⟨n,r,eq⟩ := rows_cons y ys
    rw [elem_rows x _ eq,eq]
    by_cases h : x=y <;> simp [h,Ne.symm]

private theorem run_subadd (p s : W) : (runLevel (p++s)).length ≤ (runLevel p).length+(runLevel s).length := by
  simp only [runLevel,List.length_map]
  induction p with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.singleton_append,rows_length]
      split <;> simp [parseRuns]
    | cons y ys =>
      rw [List.cons_append,rows_length,rows_length x (y::ys)]
      change _ + (if (y::(ys++s)).head?=some x then 0 else 1) ≤ _
      simp only [List.head?_cons]
      by_cases h : some y = some x <;> simp [h] at * <;> omega

private theorem run_len (s : W) : (runLevel s).length ≤ s.length := by
  simp only [runLevel,List.length_map]
  induction s with
  | nil => simp [parseRuns]
  | cons x xs ih =>
    rw [rows_length]
    split <;> simp <;> omega

private theorem rep_rows (x : ParseSymbol) (n : ℕ) :
    parseRuns (List.replicate (n+1) x)=[(x,n+1)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ (n := n+1),parseRuns,ih]
    simp

private theorem run_hold_left (p : W) :
    ∃ p0 hold, p=p0++hold ∧ (runLevel hold).length ≤ 1 ∧ ∀ mid, boundary (· ≠ ·) p0 (hold++mid) := by
  cases eq : p.reverse with
  | nil =>
    have hp : p=[] := by simpa using congrArg List.reverse eq
    exact ⟨[],[],hp,by simp [runLevel,parseRuns],by simp [boundary]⟩
  | cons x xs =>
    obtain ⟨n,rest,first,marks⟩ := leading x xs
    have split : p=rest.reverse++List.replicate (n+1) x := by
      simpa using congrArg List.reverse (eq.trans first)
    refine ⟨rest.reverse,List.replicate (n+1) x,split,by simp [runLevel,rep_rows],?_⟩
    intro mid y hy z hz
    have hxz : x=z := by simpa [List.replicate_succ] using hz
    have hrest : y∈rest.head? := by simpa using hy
    exact hxz ▸ marks y hrest

private theorem run_hold_right (s : W) :
    ∃ hold s0, s=hold++s0 ∧ (runLevel hold).length ≤ 1 ∧ ∀ mid, boundary (· ≠ ·) (mid++hold) s0 := by
  cases s with
  | nil => exact ⟨[],[],rfl,by simp [runLevel,parseRuns],by simp [boundary]⟩
  | cons x xs =>
    obtain ⟨n,rest,first,marks⟩ := leading x xs
    refine ⟨List.replicate (n+1) x,rest,first,by simp [runLevel,rep_rows],?_⟩
    intro mid y hy z hz
    have hxy : x=y := by simpa [List.getLast?_append,List.getLast?_replicate] using hy
    exact hxy ▸ (marks z hz).symm

/-- Pull all complete context runs out in both directions. The withheld prefix and
suffix may each be extremely long, but each contributes at most one run token. -/
private theorem run_context (p s : W) :
    ∃ pre post, ∀ mid : W, ∃ d : W, runLevel (p++mid++s)=pre++d++post ∧ d.length ≤ mid.length+2 := by
  obtain ⟨p0,hp,peq,pl,lp⟩ := run_hold_left p
  obtain ⟨hs,s0,seq,sl,rs⟩ := run_hold_right s
  refine ⟨runLevel p0,runLevel s0,?_⟩
  intro m
  refine ⟨runLevel ((hp++m)++hs),?_,?_⟩
  · rw [peq,seq]
    have left := stable_run p0 (hp++m++hs++s0) (by simpa [List.append_assoc] using lp (m++hs++s0))
    have right := stable_run ((hp++m)++hs) s0 (rs (hp++m))
    simpa [List.append_assoc] using left.trans (by rw [right,List.append_assoc])
  · have a := run_subadd (hp++m) hs
    have b := run_subadd hp m
    have c := run_len m
    omega

private def halfSafe (left : Finset ParseSymbol) (x y : ParseSymbol) : Prop :=
  ¬ (x∈left ∧ y∉left)

private theorem stable_half (L : Finset ParseSymbol) (a b : W)
    (h : boundary (halfSafe L) a b) :
    halfLevel L (a++b) = halfLevel L a ++ halfLevel L b := by
  induction a using halfLevel.induct L with
  | case1 => simp [halfLevel]
  | case2 x =>
    cases b with
    | nil => simp [halfLevel]
    | cons y ys =>
      have miss := h x (by simp) y (by simp)
      change ¬ (x ∈ L ∧ y ∉ L) at miss
      change halfLevel L (x::y::ys) = x::halfLevel L (y::ys)
      rw [halfLevel,if_neg miss]
  | case3 x y xs hit ih =>
    have rr := ih (shortened (shortened h))
    rw [List.cons_append,List.cons_append,halfLevel,if_pos hit]
    conv_rhs => rw [halfLevel,if_pos hit,List.cons_append]
    rw [rr]
  | case4 x y xs miss ih =>
    have rr := ih (shortened h)
    rw [List.cons_append,List.cons_append,halfLevel,if_neg miss]
    conv_rhs => rw [halfLevel,if_neg miss,List.cons_append]
    rw [←List.cons_append,rr]

private theorem half_len (L : Finset ParseSymbol) (s : W) :
    (halfLevel L s).length ≤ s.length := by
  induction s using halfLevel.induct L with
  | case1 => rfl
  | case2 _ => rfl
  | case3 x y xs hit ih =>
    rw [halfLevel,if_pos hit]
    simp only [List.length_cons]
    omega
  | case4 x y xs miss ih =>
    rw [halfLevel,if_neg miss]
    simp only [List.length_cons] at *
    omega

private theorem half_hold_left (L : Finset ParseSymbol) (p : W) :
    ∃ p0 hold, p=p0++hold ∧ hold.length ≤ 1 ∧ ∀ mid, boundary (halfSafe L) p0 (hold++mid) := by
  cases eq : p.reverse with
  | nil =>
    have hp : p=[] := by simpa using congrArg List.reverse eq
    exact ⟨[],[],hp,by simp,by simp [boundary]⟩
  | cons x xs =>
    have split : p=xs.reverse++[x] := by simpa using congrArg List.reverse eq
    by_cases hx : x∈L
    · refine ⟨xs.reverse,[x],split,by simp,?_⟩
      intro mid y _ z hz pair
      have ex : x=z := by simpa using hz
      exact pair.2 (ex ▸ hx)
    · refine ⟨p,[],by simp,by simp,?_⟩
      intro mid y hy z _ pair
      have ex : x=y := by simpa [split,List.getLast?_append] using hy
      exact hx (ex.symm ▸ pair.1)

private theorem half_hold_right (L : Finset ParseSymbol) (s : W) :
    ∃ hold s0, s=hold++s0 ∧ hold.length ≤ 1 ∧ ∀ mid, boundary (halfSafe L) (mid++hold) s0 := by
  cases s with
  | nil => exact ⟨[],[],rfl,by simp,by simp [boundary]⟩
  | cons x xs =>
    by_cases hx : x∈L
    · refine ⟨[],x::xs,rfl,by simp,?_⟩
      intro mid y _ z hz pair
      have ex : x=z := by simpa using hz
      exact pair.2 (ex ▸ hx)
    · refine ⟨[x],xs,rfl,by simp,?_⟩
      intro mid y hy z _ pair
      have ex : x=y := by simpa [List.getLast?_append] using hy
      exact hx (ex.symm ▸ pair.1)

private theorem half_context (L : Finset ParseSymbol) (p s : W) :
    ∃ pre post, ∀ mid : W, ∃ d : W,
      halfLevel L (p++mid++s)=pre++d++post ∧ d.length ≤ mid.length+2 := by
  obtain ⟨p0,hp,peq,pl,lp⟩ := half_hold_left L p
  obtain ⟨hs,s0,seq,sl,rs⟩ := half_hold_right L s
  refine ⟨halfLevel L p0,halfLevel L s0,?_⟩
  intro m
  refine ⟨halfLevel L ((hp++m)++hs),?_,?_⟩
  · rw [peq,seq]
    have left := stable_half L p0 (hp++m++hs++s0) (by simpa [List.append_assoc] using lp (m++hs++s0))
    have right := stable_half L ((hp++m)++hs) s0 (rs (hp++m))
    simpa [List.append_assoc] using left.trans (by rw [right,List.append_assoc])
  · have a := half_len L ((hp++m)++hs)
    simp only [List.length_append] at a
    omega

private theorem one_round (side : Finset ParseSymbol) {a b : W} {U V : ℕ} (h : ParseEdit a b U V) :
    ParseEdit (halfLevel side (runLevel a)) (halfLevel side (runLevel b)) (U+4) (V+4) := by
  obtain ⟨p,old,new,s,rfl,rfl,hu,hv⟩ := h
  obtain ⟨rp,rs,rchain⟩ := run_context p s
  obtain ⟨u0,eu,lu⟩ := rchain old
  obtain ⟨v0,ev,lv⟩ := rchain new
  obtain ⟨hp,hs,hchain⟩ := half_context side rp rs
  obtain ⟨u1,fu,hu1⟩ := hchain u0
  obtain ⟨v1,fv,hv1⟩ := hchain v0
  exact ⟨hp,u1,v1,hs,by rw [eu,fu],by rw [ev,fv],by omega,by omega⟩

theorem solution (a b : List ParseSymbol) (u v : ℕ)
    (h : ParseEdit a b u v) (masks : List (Finset ParseSymbol)) :
    ParseEdit (parseRounds a masks) (parseRounds b masks)
      (u+4*masks.length) (v+4*masks.length) := by
  induction masks generalizing a b u v with
  | nil => simpa [parseRounds] using h
  | cons mask masks ih =>
    have rr := ih _ _ _ _ (one_round mask h)
    simpa [parseRounds,Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using rr
