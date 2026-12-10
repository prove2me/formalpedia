-- Prove2me | solution 1 for DynApproxIdx.Main.exact_raw_query_answers
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:44:16.843237+00:00
-- url     : https://prove2.me/submissions/a4005015-07fb-436d-b3ef-e0c436ca93d1

import Definitions.hex_e3.hex_d2.Def_DynApproxIdx_Main_ExactRawQuery
import Theorems.hex_fc.hex_09.Thm_DynApproxIdx_Main_greedy_prefix_edit_search
import Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata

open DynApproxIdx.Main DynApproxIdx.Main.ShortWindow DynApproxIdx.Main.NativeRawSearch
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.GreedyPrefix DynApproxIdx.Main.SubstitutionErrata
open HammingSumset729.Approximation PMEdits.Main
set_option maxHeartbeats 1500000

private def fragMatch (k : ℕ) (P U : List ℕ) : QKind → Prop
  | .oneE | .allE => ed P U ≤ k
  | .oneH | .allH => U.length = P.length ∧ HammingSumset729.Approximation.distance P U ≤ k

private theorem frag_length (T : List ℕ) (a b : ℕ) (h : b ≤ T.length) :
    (frag T a b).length = b - a := by
  simp [frag]
  omega

private theorem present {k a : ℕ} {P T : List ℕ} {κ : QKind} :
    a ∈ queryPositions k P T κ ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧ fragMatch k P (frag T a b) κ := by
  have edit : a ∈ Occ k P T ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧ ed P (frag T a b) ≤ k :=
    ⟨fun h => h.2, fun ⟨b,ha,hb,h⟩ => ⟨ha.trans hb,b,ha,hb,h⟩⟩
  have ham : a ∈ OccH k P T ↔ ∃ b, a ≤ b ∧ b ≤ T.length ∧
      (frag T a b).length = P.length ∧ HammingSumset729.Approximation.distance P (frag T a b) ≤ k := by
    constructor
    · rintro ⟨hlen,hd⟩
      exact ⟨_,Nat.le_add_right a P.length,hlen,by rw [frag_length T _ _ hlen]; omega,hd⟩
    · rintro ⟨b,ha,hb,hl,hr⟩
      rw [frag_length _ _ _ hb] at hl
      have beq : b = a + P.length := by omega
      exact ⟨beq ▸ hb,beq ▸ hr⟩
  cases κ with
  | oneE | allE => exact edit
  | oneH | allH => exact ham

private theorem match_spec (p s : Word) (k : ℕ) :
    hits k p s=if p.length ≤ s.length ∧ distance p (s.take p.length) ≤ k then 1 else 0 := by
  induction p generalizing s k with
  | nil => simp [hits,distance]
  | cons x p ih =>
    cases s with
    | nil => simp [hits]
    | cons y s =>
      by_cases h : x=y
      · subst y
        have er : hits k (x::p) (x::s)=hits k p s := by cases k <;> simp [hits]
        have ed : distance (x::p) (x::s.take p.length) = distance p (s.take p.length) := by
          simp [distance]
        simp only [er,List.length_cons,List.take_succ_cons,ed,Nat.add_le_add_iff_right]
        exact ih s k
      · cases k with
        | zero => simp [hits,h,distance]
        | succ k => simpa [hits,h,distance,List.filter_cons] using ih s k

private theorem same_head (k x : ℕ) (p s : Word) : hits k (x::p) (x::s)=hits k p s := by cases k <;> simp [hits]
private theorem empty_pattern (k : ℕ) (s : Word) : hits k [] s=1 := by rw [hits]
private theorem lcp_bound (a b : Word) : lcp a b ≤ min a.length b.length := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [lcp]
    | cons y b => have ready := ih b;by_cases h : x=y
                  · simp [lcp,h];omega
                  · simp [lcp,h]
private theorem lcp_take (x y : Word) (m n : ℕ) :
    lcp (x.take m) (y.take n)=min (min m n) (lcp x y) := by
  induction x generalizing y m n with
  | nil => simp [lcp]
  | cons a xs ih =>
    cases y with
    | nil => simp [lcp]
    | cons b ys =>
      cases m with
      | zero => simp [lcp]
      | succ m =>
        cases n with
        | zero => simp [lcp]
        | succ n => by_cases e : a=b
                    · simp [lcp,e,ih];omega
                    · simp [lcp,e]

private theorem strips (x y : Word) : strip x y=(x.drop (lcp x y), y.drop (lcp x y)) := by
  induction x generalizing y with
  | nil => simp [strip,lcp]
  | cons a xs ih =>
    cases y with
    | nil => simp [strip,lcp]
    | cons b ys => by_cases same : a=b <;> simp [strip,lcp,same,ih,Nat.add_comm 1]

private theorem left_stripped (x y : Word) (k : ℕ) : hits k (strip x y).1 (strip x y).2=hits k x y := by
  induction x generalizing y with
  | nil => simp [strip]
  | cons a xs ih =>
    cases y with
    | nil => simp [strip]
    | cons b ys => by_cases same : a=b <;> simp [strip,same,ih,same_head]

private theorem strip_head (x y : Word) (a b : ℕ) (u v : Word)
    (eq : strip x y=(a::u,b::v)) : a≠b := by
  induction x generalizing y with
  | nil => simp [strip] at eq
  | cons p ps ih =>
    cases y with
    | nil => simp [strip] at eq
    | cons q qs =>
      by_cases same : p=q
      · apply ih qs;simpa [strip,same] using eq
      · simp only [strip,if_neg same,Prod.mk.injEq,List.cons.injEq] at eq
        exact fun h => same (eq.1.1.trans (h.trans eq.2.1.symm))

private def value (edit : Bool) (k : ℕ) (p s : Word) := if edit then reports k p s else hits k p s

private theorem zero_val (edit : Bool) (p s : Word) :
    value edit 0 p s=if (strip p s).1.isEmpty then 1 else 0 := by
  cases edit with
  | true => rfl
  | false =>
    change hits 0 p s=_
    rw [←left_stripped p s 0]
    cases eq : strip p s with
    | mk x y =>
      cases x with
      | nil => simp [hits]
      | cons a xs =>
        cases y with
        | nil => simp [hits]
        | cons b ys => simp [hits,strip_head p s a b xs ys eq]

private theorem cons_val (edit : Bool) (p s : Word) (k : ℕ) :
    value edit (k+1) p s=match strip p s with
    | ([],_) => 1
    | (_::xs,[]) => if edit then value edit k xs [] else 0
    | (a::xs,b::ys) => if edit then value edit k xs (b::ys)+
        (value edit k (a::xs) ys+value edit k xs ys) else value edit k xs ys := by
  cases edit with
  | true =>
    simp only [value,if_true,reports]
    cases eq : strip p s with | mk x y => cases x <;> cases y <;> simp [Nat.add_assoc]
  | false =>
    change hits (k+1) p s=_
    rw [←left_stripped p s (k+1)]
    cases eq : strip p s with
    | mk x y =>
      cases x with
      | nil => simp [hits]
      | cons a xs =>
        cases y with
        | nil => simp [hits]
        | cons b ys => simp [hits,strip_head p s a b xs ys eq,value]

private theorem drop_prefix (x : Word) (i n : ℕ) (_fit : i ≤ n) :
    (x.take n).drop i=(x.drop i).take (n-i) := by rw [List.drop_take]

/-- A view carries two current raw offsets and all their future capped LCE
answers, as supplied by the two original named indexes. -/
private def View (read : ℕ → ℕ → ℕ × ℕ) (p q : ℕ) (x y : Word) :=
  ∀ i ≤ x.length, ∀ j ≤ y.length,
    min (min (x.length-i) (y.length-j)) (read (p+i) (q+j)).1 = lcp (x.drop i) (y.drop j)

private theorem next_view (read : ℕ → ℕ → ℕ × ℕ) (p q : ℕ) (x y : Word) (vi : View read p q x y)
    (d e : ℕ) (dx : d ≤ x.length) (ey : e ≤ y.length) :
    View read (p+d) (q+e) (x.drop d) (y.drop e) := by
  intro i hi j hj
  rw [List.length_drop] at hi hj
  have t := vi (d+i) (by omega) (e+j) (by omega)
  simpa only [List.length_drop,List.drop_drop,Nat.sub_sub,Nat.add_assoc] using t

private theorem visit_value (edit : Bool) (read : ℕ → ℕ → ℕ × ℕ) (k p q : ℕ) (x y : Word) (vi : View read p q x y) :
    (visit edit read k p q x.length y.length).score=value edit k x y := by
  induction k generalizing p q x y with
  | zero =>
    let d:=lcp x y
    have jump : min (min x.length y.length) (read p q).1=d := by simpa [d] using vi 0 (by omega) 0 (by omega)
    have cap := lcp_bound x y
    change d ≤ min x.length y.length at cap
    rw [visit,zero_val,jump,strips]
    by_cases done : d=x.length
    · change _=if (x.drop d).isEmpty then 1 else 0
      simp [done,charge,stop]
    · have live : ¬(x.drop d).isEmpty := by simp;omega
      change _=if (x.drop d).isEmpty then 1 else 0
      simp [done,live,charge,stop]
  | succ k ih =>
    let d:=lcp x y
    have jump : min (min x.length y.length) (read p q).1=d := by simpa [d] using vi 0 (by omega) 0 (by omega)
    have cap := lcp_bound x y
    change d ≤ min x.length y.length at cap
    have st : strip x y=(x.drop d,y.drop d) := strips x y
    rw [visit,jump,cons_val,st]
    by_cases ex : d=x.length
    · have nil : x.drop d=[] := List.drop_of_length_le (by omega)
      simp [ex,charge,stop]
    · have dx : d < x.length := by omega
      obtain ⟨a,u,xe⟩ : ∃ a u,x.drop d=a::u := by
        cases e : x.drop d with
        | nil => have := congrArg List.length e;simp only [List.length_drop,List.length_nil] at this;omega
        | cons a xs => exact ⟨a,xs,rfl⟩
      have xt : x.drop (d+1)=u := by simpa only [List.tail_drop,List.tail_cons] using congrArg List.tail xe
      have xlength : u.length=x.length-(d+1) := by simpa using (congrArg List.length xt).symm
      by_cases ey : d=y.length
      · have nil : y.drop d=[] := List.drop_of_length_le (by omega)
        have future := next_view read p q x y vi (d+1) d (by omega) (by omega)
        rw [xt,nil,←Nat.add_assoc] at future
        have outcome := ih (p+d+1) (q+d) u [] future
        rw [xlength,List.length_nil] at outcome
        cases edit <;> simp only [if_neg ex,if_pos ey,if_true,if_false,Bool.false_eq_true,xe,nil,charge,stop,outcome]
      · have dy : d < y.length := by omega
        obtain ⟨b,v,ye⟩ : ∃ b v,y.drop d=b::v := by
          cases e : y.drop d with
          | nil => have := congrArg List.length e;simp only [List.length_drop,List.length_nil] at this;omega
          | cons b ys => exact ⟨b,ys,rfl⟩
        have yt : y.drop (d+1)=v := by simpa only [List.tail_drop,List.tail_cons] using congrArg List.tail ye
        have ylength : v.length=y.length-(d+1) := by simpa using (congrArg List.length yt).symm
        have del := next_view read p q x y vi (d+1) d (by omega) (by omega)
        have ins := next_view read p q x y vi d (d+1) (by omega) (by omega)
        have sub := next_view read p q x y vi (d+1) (d+1) (by omega) (by omega)
        rw [xt,ye,←Nat.add_assoc] at del
        rw [xe,yt,←Nat.add_assoc] at ins
        rw [xt,yt,←Nat.add_assoc,←Nat.add_assoc] at sub
        have D := ih _ _ _ _ del
        have I := ih _ _ _ _ ins
        have S := ih _ _ _ _ sub
        have lx := congrArg List.length xe
        have ly := congrArg List.length ye
        simp only [List.length_drop] at lx ly
        rw [xlength,←ly] at D
        rw [←lx,ylength] at I
        rw [xlength,ylength] at S
        cases edit <;> simp only [ex,ey,if_false,if_true,Bool.false_eq_true,xe,ye,charge,combine,D,I,S]

private theorem cutLCP (a b : Word) (n : ℕ) :
    lcp a (b.take n)=min n (lcp a b) := by
  have t := lcp_take a b a.length n
  have h := lcp_bound a b
  rw [List.take_length] at t
  omega

private theorem real_view (P T : Word) (read : ℕ→ℕ→ℕ×ℕ)
    (correct : ∀ i ≤ P.length, ∀ j ≤ T.length, (read i j).1=lcp (P.drop i) (T.drop j))
    (a e : ℕ) (ae : a ≤ e) (et : e ≤ T.length) :
    View read 0 a P (frag T a e) := by
  intro i hi j hj
  have len := frag_length T a e et
  rw [len] at hj ⊢
  rw [Nat.zero_add,correct i hi (a+j) (by omega)]
  simp only [frag,List.drop_take,List.drop_drop,cutLCP]
  have bound := lcp_bound (P.drop i) (T.drop (a+j))
  simp only [List.length_drop] at bound
  omega

private theorem value_prefix (κ : QKind) (k : ℕ) (p s : Word) :
    0 < value (canEdit κ) k p s ↔ ∃ z ≤ s.length, fragMatch k p (s.take z) κ := by
  cases κ with
  | oneE | allE => exact (greedy_prefix_edit_search k p s).1
  | oneH | allH =>
    change 0 < hits k p s ↔ _
    rw [match_spec]
    constructor
    · intro yes
      split at yes
      · next good => exact ⟨p.length,good.1,List.length_take_of_le good.1,good.2⟩
      · omega
    · rintro ⟨z,cap,len,score⟩
      rw [List.length_take_of_le cap] at len
      subst z
      rw [if_pos ⟨cap,score⟩];omega

private theorem prefix_win (κ : QKind) (k a e : ℕ) (P T : Word) (ae : a ≤ e) (et : e ≤ T.length) :
    (∃ z ≤ (frag T a e).length,fragMatch k P ((frag T a e).take z) κ) ↔
      ∃ b, a ≤ b ∧ b ≤ e ∧ fragMatch k P (frag T a b) κ := by
  have len := frag_length T a e et
  have slice (z : ℕ) (fit : z ≤ e-a) : (frag T a e).take z=frag T a (a+z) := by
    simp [frag,List.take_take,min_eq_left fit]
  constructor
  · rintro ⟨z,fit,hit⟩
    rw [slice _ (by omega)] at hit
    exact ⟨a+z,by omega,by omega,hit⟩
  · rintro ⟨b,ab,be,hit⟩
    exact ⟨b-a,by omega,by rw [slice _ (by omega),Nat.add_sub_of_le ab];exact hit⟩


private theorem matchAt (k : ℕ) (P T : List ℕ) (κ : QKind) (i : ℕ) (le : i ≤ T.length) :
    hit k P T κ i=true ↔ i ∈ queryPositions k P T κ := by
  let read := fun p q => (NativeApproximatePath.reads P T p q,0)
  have length := frag_length T i T.length le_rfl
  have observed : 0 < (visit (canEdit κ) read k 0 i P.length (T.length-i)).score ↔ i ∈ queryPositions k P T κ := by
    have result := visit_value (canEdit κ) read k 0 i P (frag T i T.length)
      (real_view P T read (fun _ _ _ _=>rfl) i T.length le le_rfl)
    rw [length] at result
    exact (by rw [result,value_prefix,prefix_win κ k i T.length P T le le_rfl,present])
  simpa [hit,read] using observed

theorem solution : ExactRawQuery.Semantics := by
  refine ⟨matchAt,?_⟩
  intro k P T κ
  let hitsList:=matchesFrom k P T κ 0 (T.length+1)
  have nodup : hitsList.Nodup := (List.nodup_range' 1).filter _
  have members (i : ℕ) : i ∈ hitsList ↔ i ∈ queryPositions k P T κ := by
    constructor
    · intro found
      obtain ⟨index,positive,eq⟩:=List.mem_range'.mp (List.mem_filter.mp found).1
      have least : i ≤ T.length := by simp at eq;omega
      exact (matchAt k P T κ i least).mp (List.mem_filter.mp found).2
    · intro truth
      obtain ⟨endPos,lower,upper,_⟩:=present.mp truth
      exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨i,by omega,by simp⟩,(matchAt k P T κ i (by omega)).mpr truth⟩
  have pick : (hitsList.take 1=[] ∧ queryPositions k P T κ=∅) ∨
      ∃ i ∈ queryPositions k P T κ,hitsList.take 1=[i] := by
    cases eq:hitsList with
    | nil =>
      apply Or.inl
      refine ⟨by simp,?_⟩
      ext i
      rw [←members,eq]
      simp
    | cons i rest =>
      exact Or.inr ⟨i,(members i).mp (by simp [eq]),by simp⟩
  cases κ
  · simpa [AnswerOK,answersFrom,reportingKind,queryPositions,hitsList] using pick
  · simpa [AnswerOK,answersFrom,reportingKind,queryPositions,hitsList] using And.intro nodup members
  · simpa [AnswerOK,answersFrom,reportingKind,queryPositions,hitsList] using pick
  · simpa [AnswerOK,answersFrom,reportingKind,queryPositions,hitsList] using And.intro nodup members
