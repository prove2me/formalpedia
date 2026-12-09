-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_compact_majority_reference
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T17:28:13.703011+00:00
-- url     : https://prove2.me/submissions/07cf2208-5ef2-40c5-87cd-3cbe269ba3d9

import Definitions.hex_23.hex_e4.Def_DynApproxIdx_Main_CompactMajorityReference
import Theorems.hex_94.hex_6b.Thm_DynApproxIdx_Main_ordered_terminal_prefix_range
open DynApproxIdx.Main CompactMajorityReference ErrataDivergence MajorityReference TerminalPrefixSearch
private theorem lcp_info (a b : Word) :
    let d := lcp a b
    d ≤ a.length ∧ d ≤ b.length ∧ a.take d = b.take d ∧
    (d < a.length → d < b.length → a.take (d+1) ≠ b.take (d+1)) := by
  induction a generalizing b with
  | nil => simp [lcp]
  | cons x a ih =>
    cases b with
    | nil => simp [lcp]
    | cons y b =>
      by_cases h : x=y
      · subst y;simpa [lcp,Nat.add_comm 1] using ih b
      · simp [lcp,h]
private theorem bounds_run (keys : Array Word) (v : Window) (p : Word) (s : Bool) :
    bounds keys v p s=run s p (words keys v) := by
  have cmp : CompactMajorityReference.probe keys v s p=test s p (words keys v) := by
    funext j
    by_cases h : j < amount v <;> simp [CompactMajorityReference.probe,test,words,List.getElem?_ofFn,h] <;> first | (cases keyCmp p (atKey keys v j) <;> rfl) | (cases keyCmp p [] <;> rfl)
  simp [bounds,run,cmp,words]
private theorem exact_range (keys : Array Word) (v : Window) (p : Word)
    (sorted : ∀ i j, i < amount v → j < amount v → i ≤ j → atKey keys v i ≤ atKey keys v j) :
    let a := bounds keys v p false
    let b := bounds keys v p true
    a.1 ≤ b.1 ∧ b.1 ≤ amount v ∧
    (∀ i, i < amount v → ((a.1 ≤ i ∧ i < b.1) ↔ p <+: atKey keys v i)) ∧
    a.2.length+b.2.length ≤ 2*Nat.clog 2 (amount v+1) := by
  have ⟨le,fit,ex,cost,_⟩ := ordered_terminal_prefix_range p (words keys v) (by
    intro i j hi hj ij;simpa [words] using sorted i j (by simpa [words] using hi) (by simpa [words] using hj) ij)
  rw [bounds_run,bounds_run]
  exact ⟨le,by simpa [words] using fit,fun i hi => by simpa [words] using ex i (by simpa [words] using hi),
    by simpa [words] using cost⟩
private theorem filter_window {α : Type} (p : α → Bool) (xs : List α) (a b : ℕ)
    (ab : a ≤ b) (fit : b ≤ xs.length)
    (ex : ∀ i (hi : i<xs.length), p xs[i]=true ↔ a ≤ i ∧ i<b) :
    xs.filter p=(xs.drop a).take (b-a) := by
  have before : (xs.take a).filter p=[] := List.filter_eq_nil_iff.mpr (by
    intro x h yes;obtain ⟨i,hi,eq⟩ := List.getElem_of_mem h
    simp only [List.length_take] at hi
    have hx : p xs[i]=true := by simpa [←eq] using yes
    have := (ex i (by omega)).mp hx;omega)
  have middle : ((xs.drop a).take (b-a)).filter p=(xs.drop a).take (b-a) := List.filter_eq_self.mpr (by
    intro x h;obtain ⟨i,hi,eq⟩ := List.getElem_of_mem h
    simp only [List.length_take,List.length_drop] at hi
    have hx := (ex (a+i) (by omega)).mpr ⟨by omega,by omega⟩
    simpa [←eq] using hx)
  have after : (xs.drop b).filter p=[] := List.filter_eq_nil_iff.mpr (by
    intro x h yes;obtain ⟨i,hi,eq⟩ := List.getElem_of_mem h
    simp only [List.length_drop] at hi
    have hx : p xs[b+i]=true := by simpa [←eq] using yes
    have := (ex (b+i) (by omega)).mp hx;omega)
  have join : xs.take a++(xs.drop a).take (b-a)++xs.drop b=xs := by
    rw [←List.take_add,show a+(b-a)=b by omega,List.take_append_drop]
  calc
    xs.filter p = (xs.take a++(xs.drop a).take (b-a)++xs.drop b).filter p := congrArg (List.filter p) join.symm
    _ = _ := by simp [before,middle,after]
private theorem pass_append (xs ys : List Word) (p : Word) :
    follow (xs++ys) p=follow xs p++follow ys p := by
  induction p generalizing xs ys with
  | nil => rfl
  | cons c cs ih => simpa [follow,child] using ih (child c xs) (child c ys)
private theorem follow_nil (p : Word) : follow [] p=[] := by induction p <;> simp_all [follow,child]
private theorem follow_one (x p : Word) : follow [x] p=if p <+: x then [x.drop p.length] else [] := by
  induction p generalizing x with
  | nil => simp [follow]
  | cons c p ih =>
    cases x with
    | nil => simp [follow,child,follow_nil]
    | cons y x => by_cases h : c=y <;> simp [follow,child,h,ih,follow_nil]
private theorem follows (xs : List Word) (p : Word) :
    follow xs p=(xs.filter (fun x => decide (p <+: x))).map (fun x => x.drop p.length) := by
  induction xs with
  | nil => simp [follow_nil]
  | cons x xs ih =>
    rw [show x::xs=[x]++xs by rfl,pass_append,follow_one,ih]
    by_cases h : p <+: x <;> simp [h]
private theorem view_follow (keys : Array Word) (v : Window) (p : Word)
    (sorted : ∀ i j, i < amount v → j < amount v → i ≤ j → atKey keys v i ≤ atKey keys v j) :
    let a := (bounds keys v p false).1
    let b := (bounds keys v p true).1
    follow (words keys v) p = words keys ⟨v.lo+a,v.lo+b,v.offset+p.length⟩ := by
  intro a b
  obtain ⟨ab,fit,ex,_⟩ := exact_range keys v p sorted
  change a ≤ b at ab
  change b ≤ amount v at fit
  rw [follows, filter_window _ _ a b ab (by simpa [words] using fit) (by
    intro i hi;simpa [words] using (ex i (by simpa [words] using hi)).symm)]
  apply List.ext_getElem
  · simp [words,amount] at *;omega
  · intro i h1 h2
    simp [words,atKey,List.drop_drop,Nat.add_assoc]
private theorem take_order (n : ℕ) (u v : Word) (h : u≤v) : u.take n ≤ v.take n := by
  rcases lt_or_eq_of_le h with lt|rfl
  · clear h
    induction n generalizing u v with
    | zero => simp
    | succ n ih =>
      cases lt with
      | nil => exact le_of_lt List.Lex.nil
      | rel h => exact le_of_lt (List.Lex.rel h)
      | @cons c us vs h =>
        rcases lt_or_eq_of_le (ih _ _ h) with l | e
        · exact le_of_lt (List.Lex.cons l)
        · simp [e]
  · rfl
private theorem common_spec (keys : Array Word) (v : Window)
    (nz : 0 < amount v)
    (sorted : ∀ i j, i < amount v → j < amount v → i ≤ j → atKey keys v i ≤ atKey keys v j) :
    let d := shared keys v
    let p := (atKey keys v 0).take d
    p.length=d ∧ (∀ i, i < amount v → p <+: atKey keys v i) ∧
    ∀ q : Word, (∀ i, i < amount v → q <+: atKey keys v i) → q.length ≤ d := by
  intro d p
  have ⟨a,b,same,diff⟩ := lcp_info (atKey keys v 0) (atKey keys v (amount v-1))
  change d ≤ _ at a b
  change (atKey keys v 0).take d=(atKey keys v (amount v-1)).take d at same
  have len : p.length=d := by simp [p,Nat.min_eq_left a]
  refine ⟨len,?_,?_⟩
  · intro i hi;rw [List.prefix_iff_eq_take,len]
    apply le_antisymm (take_order d _ _ (sorted 0 i nz hi (by omega)))
    have upper := take_order d _ _ (sorted i (amount v-1) hi (by omega) (by omega))
    simpa [p,same] using upper
  · intro q h
    have fq := h 0 nz
    have lq := h (amount v-1) (by omega)
    by_contra! less
    have e1 := fq.length_le
    have e2 := lq.length_le
    have e := (List.prefix_iff_eq_take.mp fq).symm.trans (List.prefix_iff_eq_take.mp lq)
    have t := congrArg (List.take (d+1)) e
    simp only [List.take_take,Nat.min_eq_left (by omega : d+1 ≤ q.length)] at t
    exact diff (by change d < _;omega) (by change d < _;omega) t
private theorem nodes (keys : List Word) (c : ℕ) (s : Word) :
    (child c keys).count s=keys.count (c::s) := by
  induction keys with
  | nil => simp [child]
  | cons w keys ih =>
    cases w with
    | nil => simpa [child] using ih
    | cons x xs =>
      by_cases h : c=x
      · subst x
        by_cases e : xs=s <;> simp [child,e,ih] at *
      · simpa [child,List.count_cons,h,Ne.symm h] using ih

private theorem two (keys : List Word) (c d : ℕ) (ne : c≠d) :
    (child c keys).length + (child d keys).length ≤ keys.length := by
  induction keys with
  | nil => simp [child]
  | cons w keys ih =>
    cases w with
    | nil => exact ih.trans (Nat.le_succ _)
    | cons x xs =>
      by_cases h : c=x <;> by_cases q : d=x <;>
        simp_all only [child,List.filterMap_cons,if_true,if_false,List.length_cons] <;> omega

private theorem get_child (keys : List Word) (c : ℕ) :
    (child c keys).length ≤ keys.length := List.length_filterMap_le _ _

private theorem choose_light (keys : List Word) (c : ℕ) (ne : choose keys ≠ some c) :
    2*(child c keys).length ≤ keys.length := by
  by_contra! h
  have non : (child c keys) ≠ [] := by intro e;rw [e] at h;simp at h
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ non
  have positive : 0 < keys.count (c::s) := by rw [←nodes];exact List.count_pos_iff.mpr hs
  have mem : c∈keys.filterMap List.head? := List.mem_filterMap.mpr
    ⟨c::s,List.count_pos_iff.mp positive,rfl⟩
  cases eq : choose keys with
  | none =>
    change List.find? _ _ = none at eq
    have := List.find?_eq_none.mp eq c mem
    simp [h] at this
  | some d =>
    have diff : c≠d := by rintro rfl;exact ne eq
    have hd := List.find?_some eq
    change decide (keys.length < 2*(child d keys).length)=true at hd
    have l := of_decide_eq_true hd
    have := two keys c d diff
    omega

private theorem shorter (keys : List Word) (f c : ℕ) (maxlen : ∀ s∈keys, s.length≤f+1) :
    ∀ s∈child c keys, s.length≤f := by
  intro s hs
  have count := List.count_pos_iff.mpr hs
  rw [nodes] at count
  have le := maxlen (c::s) (List.count_pos_iff.mp count)
  simpa using le

private theorem height_bound (keys : List Word) : ∀ s∈keys, s.length ≤ height keys := by
  induction keys with
  | nil => simp
  | cons w keys ih =>
    intro s h
    rcases List.mem_cons.mp h with rfl|hs
    · exact le_max_left _ _
    · exact (ih _ hs).trans (le_max_right _ _)

private theorem height_le (xs : List Word) (f : ℕ) (h : ∀ s∈xs,s.length ≤ f) : height xs ≤ f := by
  induction xs with
  | nil => simp [height]
  | cons x xs ih => exact max_le (h _ (by simp)) (ih (fun s hs => h _ (by simp [hs])))
private theorem stable_path (xs : List Word) (m n : ℕ) (bm : height xs ≤ m) (bn : height xs ≤ n) :
    path m xs=path n xs := by
  induction m generalizing xs n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      have no : choose xs=none := by
        cases eq : choose xs with
        | none => rfl
        | some c =>
          have yes := List.find?_some eq
          change decide (xs.length < 2*(child c xs).length)=true at yes
          have pos := of_decide_eq_true yes
          have ne : child c xs ≠ [] := by intro nil;simp [nil] at pos
          obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil _ ne
          have x := List.count_pos_iff.mpr hs
          rw [nodes] at x
          have := height_bound xs (c::s) (List.count_pos_iff.mp x)
          simp at this;omega
      simp [path,no]
  | succ m ih =>
    cases n with
    | zero =>
      have zero : ∀ s ∈ xs, s=[] := by
        intro s hs;apply List.length_eq_zero_iff.mp;have := height_bound xs s hs;omega
      have emptyHeads : xs.filterMap List.head?=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro c h;obtain ⟨s,hs,cg⟩ := List.mem_filterMap.mp h;rw [zero s hs] at cg;cases cg
      simp [path,choose,emptyHeads]
    | succ n =>
      cases eq : choose xs with
      | none => simp [path,eq]
      | some c =>
        simp only [path,eq,List.cons.injEq,true_and]
        exact ih (child c xs) n (height_le _ _ (shorter xs m c (fun s hs => (height_bound xs s hs).trans bm)))
          (height_le _ _ (shorter xs n c (fun s hs => (height_bound xs s hs).trans bn)))
private theorem heavy_step (xs : List Word) :
    heavy xs = match choose xs with | none => [] | some c => c::heavy (child c xs) := by
  have work := stable_path xs (height xs) (height xs+1) le_rfl (by omega)
  change path (height xs) xs=_
  rw [work,path];cases eq : choose xs with
  | none => rfl
  | some c =>
    simp only [List.cons.injEq,true_and,heavy]
    exact stable_path _ _ _ (height_le _ _ (shorter xs (height xs) c (fun s hs => (height_bound xs s hs).trans (by omega)))) le_rfl
private theorem choose_iff (xs : List Word) (c : ℕ) :
    choose xs=some c ↔ xs.length < 2*(child c xs).length := by
  constructor
  · intro h;have yes := List.find?_some h;exact of_decide_eq_true yes
  · intro h;by_contra no;have := choose_light xs c no;omega
private theorem common_heavy (xs : List Word) (p : Word) (ne : xs≠[]) :
    heavy (xs.map (fun x => p++x))=p++heavy xs := by
  induction p with
  | nil => simp
  | cons c cs ih =>
    let ys := xs.map (fun x => cs++x)
    have consed : (xs.map (fun x => (c::cs)++x))=ys.map (List.cons c) := by simp [ys,List.map_map]
    have same : child c (ys.map (List.cons c))=ys := by
      induction ys with
      | nil => rfl
      | cons x l ih => simpa [child] using ih
    have nz : 0<ys.length := by simpa [ys] using List.length_pos_iff.mpr ne
    have yes : choose (ys.map (List.cons c))=some c := (choose_iff _ _).mpr (by simp [same];omega)
    rw [consed,heavy_step,yes];change c::heavy (child c (ys.map (List.cons c)))=_;rw [same];exact congrArg (List.cons c) ih
private theorem common_factor (xs : List Word) (p : Word) (ne : xs≠[])
    (all : ∀ x∈xs,p <+: x) : heavy xs=p++heavy (follow xs p) ∧ (follow xs p).length=xs.length := by
  have expand : follow xs p=xs.map (fun x => x.drop p.length) := by
    rw [follows,List.filter_eq_self.mpr (fun x hx => decide_eq_true (all x hx))]
  have rep : (follow xs p).map (fun x => p++x)=xs := by
    rw [expand,List.map_map]
    conv_rhs => rw [←List.map_id (l:=xs)]
    apply List.map_congr_left
    intro x hx
    exact List.prefix_iff_eq_append.mp (all x hx)
  have size : (follow xs p).length=xs.length := by simp [expand]
  exact ⟨(congrArg heavy rep.symm).trans (common_heavy (follow xs p) p (by intro h;simp [h] at size;exact ne (List.length_eq_zero_iff.mp (by omega)))),size⟩
private theorem follow_join (xs : List Word) (p q : Word) : follow xs (p++q)=follow (follow xs p) q := by
  induction p generalizing xs with
  | nil => rfl
  | cons c p ih => exact ih _
private def Sorted (keys : Array Word) (v : Window) :=
  ∀ i j, i < amount v → j < amount v → i ≤ j → atKey keys v i ≤ atKey keys v j
private theorem append_cancel_le (p a b : Word) (h : p++a ≤ p++b) : a ≤ b := by
  induction p with
  | nil => exact h
  | cons x p ih =>
    apply ih
    rcases lt_or_eq_of_le h with lt|eq
    · apply le_of_lt;simpa [List.cons_lt_cons_iff] using lt
    · exact le_of_eq (List.cons.inj eq).2
private theorem pick_window (keys : Array Word) (v : Window) (nz : 0 < amount v) (sorted : Sorted keys v) :
    let d := shared keys v
    let p := (atKey keys v 0).take d
    let ws := words keys v
    let sub := follow ws p
    ∀ c, choose sub=some c ↔
      (p++[c] <+: atKey keys v (amount v/2)) ∧ amount v <
        2*((bounds keys v (p++[c]) true).1-(bounds keys v (p++[c]) false).1) := by
  intro d p ws sub c
  obtain ⟨len,all,_⟩ := common_spec keys v nz sorted
  have prefixAll (x : Word) (hx : x∈ws) : p <+: x := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    simpa [ws,words] using all i (by simpa [ws,words] using hi)
  have size := (common_factor ws p (by intro h;have l := congrArg List.length h;simp [ws,words] at l;omega) prefixAll).2
  have sublen : sub.length=amount v := size.trans (by simp [ws,words])
  let a := (bounds keys v (p++[c]) false).1
  let b := (bounds keys v (p++[c]) true).1
  have val := view_follow keys v (p++[c]) sorted
  rw [follow_join] at val
  change child c sub=_ at val
  have cells : (child c sub).length=b-a := by rw [val];simp [words,amount,a,b];omega
  rw [choose_iff,cells,sublen]
  obtain ⟨ab,fit,ex,_⟩ := exact_range keys v (p++[c]) sorted
  change a ≤ b at ab
  change b ≤ amount v at fit
  constructor
  · intro yes
    refine ⟨(ex (amount v/2) (by omega)).mp ?_,yes⟩
    change a ≤ amount v/2 ∧ amount v/2 < b;omega
  · exact And.right
private theorem branch_spec (keys : Array Word) (v : Window) (nz : 0 < amount v) (sorted : Sorted keys v) :
    let step := branch keys v
    step.probes ≤ 2*Nat.clog 2 (amount v+1) ∧
    match step.next with
    | none => heavy (words keys v)=(atKey keys v 0).take step.common
    | some w =>
      0 < amount w ∧ amount w < amount v ∧ v.lo ≤ w.lo ∧ w.hi ≤ v.hi ∧ Sorted keys w ∧
      ∃ p : Word, w.offset=v.offset+p.length ∧ heavy (words keys v)=p++heavy (words keys w) ∧
        ∀ j, j < amount w → p <+: atKey keys v (w.lo-v.lo+j) := by
  let d := shared keys v
  let p := (atKey keys v 0).take d
  let xs := words keys v
  let sub := follow xs p
  let med := atKey keys v (amount v/2)
  obtain ⟨plen,all,maxp⟩ := common_spec keys v nz sorted
  change p.length=d at plen
  have non : xs ≠ [] := by intro nil;have eq := congrArg List.length nil;simp [xs,words] at eq;omega
  have base : heavy xs=p++heavy sub := (common_factor xs p non (by
    intro x h;obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h;simpa [xs,words] using all i (by simpa [xs,words] using hi))).1
  have mpre : p <+: med := all _ (by omega)
  have medp : med.take d=p := by simpa [plen] using (List.prefix_iff_eq_take.mp mpre).symm
  have only (c : ℕ) (h : choose sub=some c) :
      p++[c] <+: med := ((pick_window keys v nz sorted c).mp h).1
  by_cases more : d < med.length
  · let c := med[d]
    let q := p++[c]
    let a := (bounds keys v q false).1
    let b := (bounds keys v q true).1
    have qlen : q.length=d+1 := by simp [q,plen]
    have eq : med.take (d+1)=q := by rw [List.take_succ_eq_append_getElem more,medp]
    have qpre : q <+: med := by rw [List.prefix_iff_eq_take,qlen,eq]
    obtain ⟨ab,fit,ex,cost⟩ := exact_range keys v q sorted
    change a ≤ b at ab;change b ≤ amount v at fit
    have same (z : ℕ) (h : choose sub=some z) : z=c := by
      have e := List.prefix_iff_eq_take.mp (only z h)
      have ll : (p++[z]).length=d+1 := by simp [plen]
      rw [ll,eq] at e
      simpa [q] using e
    by_cases bigger : amount v < 2*(b-a)
    · have choice := (pick_window keys v nz sorted c).mpr ⟨qpre,bigger⟩
      change choose sub=some c at choice
      let w : Window := ⟨v.lo+a,v.lo+b,v.offset+d+1⟩
      have cut : follow xs q=words keys w := by simpa [w,qlen,Nat.add_assoc] using view_follow keys v q sorted
      rw [follow_join] at cut
      change child c sub=words keys w at cut
      have ambient : amount w=b-a := by simp [amount,w];omega
      have fine : ∀ j, j < amount w → q <+: atKey keys v (w.lo-v.lo+j) := by
        intro j hj
        have h := (ex (a+j) (by rw [ambient] at hj;omega)).mp (by change a ≤ a+j ∧ a+j < b;rw [ambient] at hj;omega)
        simpa [w] using h
      have smaller : b-a < amount v := by
        by_contra! h
        have e1 : a=0 := by omega
        have e2 : b=amount v := by omega
        have mx := maxp q (fun i hi => (ex i hi).mp (by change a ≤ i ∧ i < b;omega))
        rw [qlen] at mx;omega
      have sortedW : Sorted keys w := by
        intro i j hi hj ij
        have fi := fine i hi
        have fj := fine j hj
        simp only [w,Nat.add_sub_cancel_left] at fi fj
        have ord := sorted (a+i) (a+j) (by rw [ambient] at hi;omega) (by rw [ambient] at hj;omega) (by omega)
        have ei := List.prefix_iff_eq_append.mp fi
        have ej := List.prefix_iff_eq_append.mp fj
        have ord' := append_cancel_le q _ _ (ei.symm ▸ ej.symm ▸ ord)
        simpa [atKey,w,List.drop_drop,Nat.add_assoc,qlen] using ord'
      have res : heavy xs=q++heavy (words keys w) := by
        rw [base,heavy_step,choice];change p++c::heavy (child c sub)=_;rw [cut];simp [q]
      have actual : branch keys v=⟨d,some w,(bounds keys v q false).2.length+(bounds keys v q true).2.length⟩ := by
        dsimp only [d,med] at more eq;dsimp only [a,b] at bigger;simp [branch,more,eq,bigger,w,a,b,d]
      rw [actual]
      exact ⟨cost,by rw [ambient];omega,by rw [ambient];exact smaller,by simp [w],by dsimp [w];unfold amount at fit nz;omega,
        sortedW,q,by dsimp [w];omega,res,fine⟩
    · have no : choose sub=none := by
        cases e : choose sub with
        | none => rfl
        | some z =>
          have both := (pick_window keys v nz sorted z).mp e
          rw [same z e] at both
          exact False.elim (bigger both.2)
      have actual : branch keys v=⟨d,none,(bounds keys v q false).2.length+(bounds keys v q true).2.length⟩ := by
        dsimp only [d,med] at more eq;dsimp only [a,b] at bigger;simp [branch,more,eq,bigger,d]
      rw [actual];refine ⟨cost,?_⟩
      change heavy xs=p;rw [base,heavy_step,no];simp
  · have no : choose sub=none := by
      cases eq : choose sub with
      | none => rfl
      | some z =>
        have le := (only z eq).length_le
        simp [plen] at le;omega
    have actual : branch keys v=⟨d,none,0⟩ := by dsimp only [d,med] at more;simp [branch,more,d]
    rw [actual];refine ⟨Nat.zero_le _,?_⟩
    change heavy xs=p;rw [base,heavy_step,no];simp
private theorem build_ref (keys : Array Word) (fuel : ℕ) (v : Window) (nz : 0 < amount v)
    (bound : amount v ≤ fuel) (sorted : Sorted keys v) :
    let r := CompactMajorityReference.find keys fuel v
    v.lo ≤ r.1.1 ∧ r.1.1 < v.hi ∧ v.offset ≤ r.1.2 ∧
    (atKey keys v (r.1.1-v.lo)).take (r.1.2-v.offset)=heavy (words keys v) ∧
    r.2 ≤ amount v*(1+2*Nat.clog 2 (amount v+1)) := by
  induction fuel generalizing v with
  | zero => omega
  | succ f ih =>
    let step := branch keys v
    obtain ⟨cost,spec⟩ := branch_spec keys v nz sorted
    change step.probes ≤ _ at cost
    change (match step.next with | none => _ | some _ => _) at spec
    by_cases empty : step.next=none
    · simp only [empty] at spec
      have actual : CompactMajorityReference.find keys (f+1) v=((v.lo,v.offset+step.common),1+step.probes) := by
        simpa only [CompactMajorityReference.find,show branch keys v=step by rfl,empty]
      rw [actual]
      refine ⟨le_rfl,by change v.lo < v.hi;unfold amount at nz;omega,by dsimp;omega,by simpa using spec.symm,?_⟩
      change 1+step.probes ≤ _
      have e := Nat.mul_le_mul_right (1+2*Nat.clog 2 (amount v+1)) (show 1 ≤ amount v by omega)
      simp only [Nat.one_mul] at e;omega
    · obtain ⟨w,h⟩ := Option.ne_none_iff_exists'.mp empty
      rw [h] at spec
      obtain ⟨nw,less,ll,rr,sw,p,off,eq,common⟩ := spec
      let z := CompactMajorityReference.find keys f w
      obtain ⟨lo,hi,oe,pref,kcost⟩ := ih w nw (by omega) sw
      change w.lo ≤ z.1.1 at lo
      change z.1.1 < w.hi at hi
      change w.offset ≤ z.1.2 at oe
      change (atKey keys w (z.1.1-w.lo)).take (z.1.2-w.offset)=_ at pref
      change z.2 ≤ _ at kcost
      have actual : CompactMajorityReference.find keys (f+1) v=(z.1,1+step.probes+z.2) := by
        simpa only [CompactMajorityReference.find,show branch keys v=step by rfl,h,z]
      rw [actual]
      refine ⟨by dsimp;omega,by dsimp;omega,by dsimp;omega,?_,?_⟩
      · change (atKey keys v (z.1.1-v.lo)).take (z.1.2-v.offset)=_
        have hpre := common (z.1.1-w.lo) (by unfold amount;omega)
        rw [show w.lo-v.lo+(z.1.1-w.lo)=z.1.1-v.lo by omega] at hpre
        have tail : (atKey keys v (z.1.1-v.lo)).drop p.length=atKey keys w (z.1.1-w.lo) := by
          simp only [atKey,List.drop_drop,off,show v.lo+(z.1.1-v.lo)=z.1.1 by omega,show w.lo+(z.1.1-w.lo)=z.1.1 by omega]
        have e := List.prefix_iff_eq_take.mp hpre
        rw [show z.1.2-v.offset=p.length+(z.1.2-w.offset) by omega,List.take_add,←e,tail,pref,eq]
      · change 1+step.probes+z.2 ≤ _
        let unit := 1+2*Nat.clog 2 (amount v+1)
        have monot := Nat.clog_mono_right 2 (show amount w+1 ≤ amount v+1 by omega)
        have b1 : z.2 ≤ amount w*unit := kcost.trans (Nat.mul_le_mul_left _ (by dsimp [unit];omega))
        have b2 := Nat.mul_le_mul_right unit (show amount w+1 ≤ amount v by omega)
        rw [Nat.add_mul,Nat.one_mul] at b2
        change 1+step.probes+z.2 ≤ amount v*unit
        have one : 1+step.probes ≤ unit := by dsimp [unit];omega
        omega
theorem solution (keys : Array Word)
    (sorted : ∀ i j (hi : i<keys.size) (hj : j<keys.size), i ≤ j → keys[i] ≤ keys[j]) :
    let v : Window := ⟨0,keys.size,0⟩
    let r := CompactMajorityReference.find keys keys.size v
    (keys[r.1.1]?.getD []).take r.1.2=heavy keys.toList ∧
    (0 < keys.size → r.1.1 < keys.size) ∧
    r.2 ≤ keys.size*(1+2*Nat.clog 2 (keys.size+1)) := by
  intro v r
  by_cases nz : 0 < keys.size
  · have eq : words keys v=keys.toList := by
      apply List.ext_getElem
      · simp [words,amount,v]
      · intro i hi hj;simp [words,atKey,v,Array.getElem?_eq_getElem (by simpa using hj)]
    have so : Sorted keys v := by
      intro i j hi hj ij
      simp only [amount,v,Nat.sub_zero] at hi hj
      simpa [atKey,v,Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj] using sorted i j hi hj ij
    have ⟨_,pos,_,actual,bound⟩ := build_ref keys keys.size v (by simpa [v,amount] using nz) (by simp [v,amount]) so
    rw [eq] at actual
    exact ⟨by simpa [atKey,v,r] using actual,fun _ => pos,by simpa [amount,v,r] using bound⟩
  · have empty := Array.size_eq_zero_iff.mp (by omega : keys.size=0)
    subst keys;simp [v,r,CompactMajorityReference.find,heavy,height,path]
