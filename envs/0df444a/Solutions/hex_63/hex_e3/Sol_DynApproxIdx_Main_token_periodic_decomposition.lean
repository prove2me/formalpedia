-- Prove2me | solution 1 for DynApproxIdx.Main.token_periodic_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:49:58.24003+00:00
-- url     : https://prove2.me/submissions/2b8616f2-672e-4c49-a94f-fa5ef08e764b

import Definitions.hex_70.hex_21.Def_DynApproxIdx_Main_TokenPeriodicFactors

open DynApproxIdx.Main PMEdits.Main

private abbrev W := List ParseSymbol
private abbrev vol (s : W) := (fragmentSpelling s).length
@[local simp] private theorem vc (x : ParseSymbol) (s : W) : vol (x::s)=x.spell.length+vol s := by simp [vol,fragmentSpelling]
@[local simp] private theorem vn : vol []=0 := rfl
@[local simp] private theorem pzero (Q : List ℕ) : qpow Q 0=[] := rfl
@[local simp] private theorem psucc (Q : List ℕ) (n : ℕ) : qpow Q (n+1)=Q++qpow Q n := by simp [qpow,List.replicate_succ]
@[local simp] private theorem plen (Q : List ℕ) (n : ℕ) : (qpow Q n).length=n*Q.length := by simp [qpow]
private theorem padd (Q : List ℕ) (a b : ℕ) : qpow Q (a+b)=qpow Q a++qpow Q b := by simp only [qpow,List.replicate_add,List.flatten_append]
private theorem nested (Q : List ℕ) (a b : ℕ) : qpow (qpow Q a) b=qpow Q (a*b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [psucc,ih,show a*(b+1)=a+a*b by ring,padd]

private theorem root_word (w : List ℕ) (non : w≠[]) : ∃ Q e, Primitive Q ∧ 0<e ∧ w=qpow Q e := by
  classical
  let pred := fun n : ℕ => ∃ (Q : List ℕ) (e : ℕ), Q.length=n ∧ 0<e ∧ w=qpow Q e
  have live : ∃ n, pred n := ⟨w.length,w,1,rfl,by decide,by simp⟩
  let n:=Nat.find live
  obtain ⟨Q,e,qn,pos,qe⟩ := (show pred n from Nat.find_spec live)
  have wlen := congrArg List.length qe
  rw [plen] at wlen
  have qpos : 0<Q.length := by
    have wp := List.length_pos_iff.mpr non
    by_contra! h
    have z : Q.length=0 := by omega
    rw [z,Nat.mul_zero] at wlen; omega
  refine ⟨Q,e,⟨List.length_pos_iff.mp qpos,?_⟩,pos,qe⟩
  intro U r pow eq
  change Q=qpow U r at eq
  have l := congrArg List.length eq
  rw [plen] at l
  have up : 0<U.length := by
    by_contra! h
    have z : U.length=0 := by omega
    rw [z,Nat.mul_zero] at l; omega
  have smaller : U.length<n := by nlinarith
  apply Nat.find_min live smaller
  exact ⟨U,r*e,rfl,Nat.mul_pos (by omega) pos,by rw [qe,eq,nested]⟩

private theorem nonempty (x : ParseSymbol) (Q : List ℕ) (a : ℕ) (last first : List ℕ) (n : ℕ) (w : W) :
    tokenPeriodicFactors x Q a last first n w≠[] := by
  induction w generalizing first n with
  | nil => simp [tokenPeriodicFactors]
  | cons y ys ih => by_cases hit : y=x <;> simp [tokenPeriodicFactors,hit,ih]

private theorem flat (x : ParseSymbol) (Q : List ℕ) (a : ℕ) (sp : x.spell=qpow Q a)
    (last first : List ℕ) (n : ℕ) (w : W) :
    (tokenPeriodicFactors x Q a last first n w).flatten=first++qpow Q n++fragmentSpelling w++last := by
  induction w generalizing first n with
  | nil => simp [tokenPeriodicFactors,fragmentSpelling]
  | cons y ys ih =>
    by_cases hit : y=x
    · subst y; simp [tokenPeriodicFactors,ih,padd,sp,fragmentSpelling,List.append_assoc]
    · simp [tokenPeriodicFactors,hit,ih,fragmentSpelling,List.append_assoc]

private theorem even_factors (x : ParseSymbol) (Q : List ℕ) (a : ℕ) (last first : List ℕ) (n : ℕ) (w : W) :
    let F:=tokenPeriodicFactors x Q a last first n w
    ∀ (i : ℕ) (hi : i<F.length), i+1<F.length → Even i →
      ∃ s, F[i]=(if i=0 then first else [])++qpow Q s := by
  induction w generalizing first n with
  | nil => simp [tokenPeriodicFactors]
  | cons y ys ih =>
    by_cases eq : y=x
    · simpa only [tokenPeriodicFactors,if_pos eq] using ih first (n+a)
    · simp only [tokenPeriodicFactors,if_neg eq,List.length_cons]
      intro i hi internal e
      cases i with
      | zero => exact ⟨n,rfl⟩
      | succ i =>
        cases i with
        | zero => simp at e
        | succ i =>
          have iok : i<(tokenPeriodicFactors x Q a last [] 0 ys).length := by omega
          have eo : Even i := by rw [Nat.even_iff] at e ⊢; omega
          obtain ⟨s,es⟩ := ih [] 0 i iok (by omega) eo
          exact ⟨s,by simpa using es⟩

private theorem odd_factors (x : ParseSymbol) (Q : List ℕ) (a : ℕ) (sp : x.spell=qpow Q a)
    (last first : List ℕ) (n : ℕ) (w : W) :
    let F:=tokenPeriodicFactors x Q a last first n w
    ∀ (i : ℕ) (hi : i<F.length), Odd i → ∃ pre y post,
      w=pre++y::post ∧ y≠x ∧ F[i]=y.spell ∧ startPos F i=first.length+n*Q.length+vol pre ∧
        endPos F i=first.length+n*Q.length+vol pre+y.spell.length := by
  induction w generalizing first n with
  | nil => simp [tokenPeriodicFactors]
  | cons y ys ih =>
    by_cases eq : y=x
    · subst y
      simp only [tokenPeriodicFactors,if_true]
      intro i hi odd
      obtain ⟨pre,z,tail,form,ne,tag,s,e⟩ := ih first (n+a) i hi odd
      refine ⟨x::pre,z,tail,by rw [form];rfl,ne,tag,?_,?_⟩ <;>
        simp only [vc,sp,plen,Nat.add_mul] at * <;> omega
    · simp only [tokenPeriodicFactors,if_neg eq,List.length_cons]
      intro i hi odd
      cases i with
      | zero => simp at odd
      | succ i =>
        cases i with
        | zero => exact ⟨[],y,ys,rfl,eq,rfl,by simp [startPos],by simp [endPos,startPos,Nat.add_assoc]⟩
        | succ i =>
          let F:=tokenPeriodicFactors x Q a last [] 0 ys
          have bound : i<F.length := by dsimp [F];omega
          obtain ⟨pre,z,tail,form,ne,tag,s,e⟩ := ih [] 0 i bound (by rw [Nat.odd_iff] at odd ⊢; omega)
          refine ⟨y::pre,z,tail,by rw [form];rfl,ne,tag,?_,?_⟩
          · change startPos ((first++qpow Q n)::y.spell::F) (i+2)=_
            have res : startPos ((first++qpow Q n)::y.spell::F) (i+2)=first.length+n*Q.length+y.spell.length+startPos F i := by simp [startPos]; omega
            rw [res]; simp only [List.length_nil,Nat.zero_mul,Nat.zero_add] at s
            change startPos F i=vol pre at s; rw [s,vc];omega
          · change endPos ((first++qpow Q n)::y.spell::F) (i+2)=_
            have res : endPos ((first++qpow Q n)::y.spell::F) (i+2)=first.length+n*Q.length+y.spell.length+endPos F i := by simp [endPos,startPos];omega
            rw [res]; simp only [List.length_nil,Nat.zero_mul,Nat.zero_add] at e
            change endPos F i=vol pre+z.spell.length at e; rw [e,vc];omega

private theorem lead_run (x : ParseSymbol) (Q : List ℕ) (a : ℕ) (last first : List ℕ) (n : ℕ)
    (r : ℕ) (w : W) : tokenPeriodicFactors x Q a last first n (List.replicate r x++w)=
      tokenPeriodicFactors x Q a last first (n+r*a) w := by
  induction r generalizing n with
  | zero => simp
  | succ r ih => simp [List.replicate_succ,tokenPeriodicFactors,ih,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem last_from (x : ParseSymbol) (Q : List ℕ) (a : ℕ) (last first : List ℕ) (n r : ℕ)
    (pre : W) (y : ParseSymbol) (ne : y≠x) :
    (tokenPeriodicFactors x Q a last first n (pre++y::List.replicate r x)).getLast?=some (qpow Q (r*a)++last) := by
  induction pre generalizing first n with
  | nil =>
    simp only [List.nil_append,tokenPeriodicFactors,if_neg ne]
    have packed := lead_run x Q a last [] 0 r []
    rw [List.append_nil,Nat.zero_add] at packed
    rw [packed]; simp [tokenPeriodicFactors]
  | cons t ts ih =>
    by_cases hit : t=x
    · simpa only [List.cons_append,tokenPeriodicFactors,if_pos hit] using ih first (n+a)
    · have h := ih [] 0
      cases body : tokenPeriodicFactors x Q a last [] 0 (ts++y::List.replicate r x) with
      | nil => exact False.elim (nonempty _ _ _ _ _ _ _ body)
      | cons q qs => simpa [List.cons_append,tokenPeriodicFactors,hit,body] using h

private theorem head_factor (x : ParseSymbol) (Q : List ℕ) (e : ℕ) (last first : List ℕ) (n : ℕ) (w : W)
    (ok : last=[] ∨ ∃ z∈w, z≠x) : ∃ t, n ≤ t ∧
      (tokenPeriodicFactors x Q e last first n w).head?=some (first++qpow Q t) := by
  induction w generalizing first n with
  | nil =>
    have en : last=[] := by simpa using ok
    exact ⟨n,le_rfl,by simp [tokenPeriodicFactors,en]⟩
  | cons y ys ih =>
    by_cases hit : y=x
    · subst y
      have ko : last=[] ∨ ∃ z∈ys, z≠x := by simpa using ok
      obtain ⟨k,le,h⟩ := ih first (n+e) ko
      exact ⟨k,by omega,by simpa [tokenPeriodicFactors] using h⟩
    · exact ⟨n,le_rfl,by simp [tokenPeriodicFactors,hit]⟩

private theorem last_factor (x : ParseSymbol) (Q : List ℕ) (e : ℕ) (tail first : List ℕ) (b n : ℕ) (w : W)
    (ok : first=[] ∨ ∃ z∈w, z≠x) : ∃ k,
      (tokenPeriodicFactors x Q e (qpow Q b++tail) first n w).getLast?=some (qpow Q k++tail) := by
  induction w generalizing first n with
  | nil =>
    have emp : first=[] := by simpa using ok
    exact ⟨n+b,by simp [tokenPeriodicFactors,emp,padd,List.append_assoc]⟩
  | cons y ys ih =>
    by_cases hit : y=x
    · subst y
      have k : first=[] ∨ ∃ z∈ys, z≠x := by simpa using ok
      simpa [tokenPeriodicFactors] using ih first (n+e) k
    · obtain ⟨k,h⟩ := ih [] 0 (Or.inl rfl)
      cases body : tokenPeriodicFactors x Q e (qpow Q b++tail) [] 0 ys with
      | nil => exact False.elim (nonempty _ _ _ _ _ _ _ body)
      | cons a t => exact ⟨k,by simpa [tokenPeriodicFactors,hit,body] using h⟩

private theorem decomp (x : ParseSymbol) (Q : List ℕ) (a : ℕ) (sp : x.spell=qpow Q a)
    (i j b n : ℕ) (w : W) (left : i ≤ Q.length) (right : j<Q.length)
    (positive : ∀ t∈w, t.spell≠[])
    (valid : (i=Q.length ∧ b=0 ∧ j=0) ∨ ∃ z∈w, z≠x) :
    let pre:=frag Q i Q.length
    let post:=qpow Q b++frag Q 0 j
    let F:=tokenPeriodicFactors x Q a post pre n w
    IsQDecomp Q (pre++qpow Q n++fragmentSpelling w++post) F := by
  let pre:=frag Q i Q.length
  let post:=qpow Q b++frag Q 0 j
  let F:=tokenPeriodicFactors x Q a post pre n w
  have front : post=[] ∨ ∃ z∈w, z≠x := by
    rcases valid with ⟨_,bb,jj⟩|h
    · left; simp [post,bb,jj,frag]
    · exact Or.inr h
  have back : pre=[] ∨ ∃ z∈w, z≠x := by
    rcases valid with ⟨ii,_,_⟩|h
    · left; simp [pre,ii,frag]
    · exact Or.inr h
  obtain ⟨s,_,sh⟩ := head_factor x Q a post pre n w front
  obtain ⟨t,th⟩ := last_factor x Q a (frag Q 0 j) pre b n w back
  refine ⟨nonempty _ _ _ _ _ _ _,flat _ _ _ sp _ _ _ _,⟨i,s,left,sh⟩,?_,?_,⟨j,t,right,th⟩⟩
  · intro l hl lo hi even
    obtain ⟨z,tag⟩ := even_factors x Q a post pre n w l hl hi even
    exact ⟨z,by simpa [Nat.ne_of_gt lo] using tag⟩
  · intro l hl _ _ odd
    obtain ⟨before,z,after,eq,_,tag,_,_⟩ := odd_factors x Q a sp post pre n w l hl odd
    rw [tag]; exact positive _ (by rw [eq];simp)

private theorem partial_left (Q : List ℕ) (a d : ℕ) :
    ∃ i n, i ≤ Q.length ∧ (qpow Q a).drop d=frag Q i Q.length++qpow Q n := by
  induction a generalizing d with
  | zero => exact ⟨Q.length,0,le_rfl,by simp [frag]⟩
  | succ a ih =>
    by_cases inside : d<Q.length
    · refine ⟨d,a,inside.le,?_⟩
      rw [psucc,List.drop_append_of_le_length inside.le]
      simp [frag]
    · obtain ⟨i,n,bound,eq⟩ := ih (d-Q.length)
      refine ⟨i,n,bound,?_⟩
      rwa [psucc,List.drop_append,List.drop_eq_nil_of_le (by omega : Q.length ≤ d),List.nil_append]

private theorem partial_right (Q : List ℕ) (a d : ℕ) (pos : 0<Q.length) :
    ∃ j b, j<Q.length ∧ (qpow Q a).take d=qpow Q b++frag Q 0 j := by
  induction a generalizing d with
  | zero => exact ⟨0,0,pos,by simp [frag]⟩
  | succ a ih =>
    by_cases inside : d<Q.length
    · exact ⟨d,0,inside,by rw [psucc,List.take_append_of_le_length inside.le]; simp [frag]⟩
    · obtain ⟨j,b,lim,eq⟩ := ih (d-Q.length)
      exact ⟨j,b+1,lim,by rw [psucc,List.take_append,List.take_of_length_le (by omega : Q.length ≤ d),eq,psucc,List.append_assoc]⟩

theorem solution (x : ParseSymbol) (alive : x.spell≠[]) :
    ∃ (Q : List ℕ) (a : ℕ), Primitive Q ∧ 0<a ∧ x.spell=qpow Q a ∧
      (∀ w : List ParseSymbol, (∀ t∈w, t.spell≠[]) →
        let F:=tokenPeriodicFactors x Q a [] [] 0 w
        IsQDecomp Q (fragmentSpelling w) F ∧
        ∀ (i : ℕ) (hi : i<F.length), Odd i → ∃ pre y post,
          w=pre++y::post ∧ y≠x ∧ F[i]=y.spell ∧ startPos F i=(fragmentSpelling pre).length ∧
            endPos F i=(fragmentSpelling pre).length+y.spell.length) ∧
      ∀ (w : List ParseSymbol) (d t : ℕ), (∀ z∈w, z.spell≠[]) → (∃ z∈w, z≠x) →
        ∃ i n j b : ℕ, i ≤ Q.length ∧ j<Q.length ∧
          x.spell.drop d=frag Q i Q.length++qpow Q n ∧ x.spell.take t=qpow Q b++frag Q 0 j ∧
          let F:=tokenPeriodicFactors x Q a (qpow Q b++frag Q 0 j) (frag Q i Q.length) n w
          IsQDecomp Q (x.spell.drop d++fragmentSpelling w++x.spell.take t) F ∧
          (∀ (k : ℕ) (hk : k<F.length), Odd k → ∃ pre y post,
            w=pre++y::post ∧ y≠x ∧ F[k]=y.spell ∧
              startPos F k=(x.spell.drop d).length+(fragmentSpelling pre).length ∧
              endPos F k=(x.spell.drop d).length+(fragmentSpelling pre).length+y.spell.length) ∧
          (∀ (r : ℕ) (y : ParseSymbol) (s : List ParseSymbol), y≠x → w=List.replicate r x++y::s →
            qpow Q (r*a) <:+ F.headD []) ∧
          ∀ (r : ℕ) (y : ParseSymbol) (s : List ParseSymbol), y≠x → w=s++y::List.replicate r x →
            qpow Q (r*a) <+: F.getLastD [] := by
  obtain ⟨Q,a,primitive,pos,power⟩ := root_word _ alive
  have qpos := List.length_pos_iff.mpr primitive.1
  refine ⟨Q,a,primitive,pos,power,?_,?_⟩
  · intro w positive
    constructor
    · have h := decomp x Q a power Q.length 0 0 0 w le_rfl qpos positive (Or.inl ⟨rfl,rfl,rfl⟩)
      simpa [frag] using h
    · intro i valid odd
      simpa only [List.length_nil,Nat.zero_mul,Nat.zero_add,vol] using odd_factors x Q a power [] [] 0 w i valid odd
  · intro w d t positive has
    obtain ⟨i,n,lim,lEq⟩ := partial_left Q a d
    obtain ⟨j,b,jlim,rEq⟩ := partial_right Q a t qpos
    rw [←power] at lEq rEq
    let pre:=frag Q i Q.length
    let post:=qpow Q b++frag Q 0 j
    let F:=tokenPeriodicFactors x Q a post pre n w
    refine ⟨i,n,j,b,lim,jlim,lEq,rEq,?_,?_,?_,?_⟩
    · rw [lEq,rEq]; exact decomp _ _ _ power _ _ _ _ _ lim jlim positive (Or.inr has)
    · intro k hk odd
      have eq := congrArg List.length lEq
      change (x.spell.drop d).length=(pre++qpow Q n).length at eq
      rw [List.length_append,plen] at eq
      simpa only [eq,vol] using odd_factors x Q a power post pre n w k hk odd
    · intro r y s miss wEq
      change qpow Q (r*a) <:+ F.headD []
      have powHead : F.headD []=pre++qpow Q (n+r*a) := by
        change (tokenPeriodicFactors x Q a post pre n w).headD _=_
        rw [wEq,lead_run]; simp [tokenPeriodicFactors,miss]
      rw [powHead,padd]; exact ⟨pre++qpow Q n,by simp [List.append_assoc]⟩
    · intro r y s miss wEq
      change qpow Q (r*a) <+: F.getLastD []
      have h := last_from x Q a post pre n r s y miss
      change (tokenPeriodicFactors x Q a post pre n (s++y::List.replicate r x)).getLast?=_ at h
      rw [←wEq] at h
      change F.getLast?=_ at h
      have goal : F.getLastD []=qpow Q (r*a)++post := by rw [List.getLastD_eq_getLast?,h]; rfl
      exact ⟨post,goal.symm⟩
