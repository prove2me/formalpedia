-- Prove2me | solution 1 for DynApproxIdx.Main.common_maximal_edit_split
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:45:16.599677+00:00
-- url     : https://prove2.me/submissions/a90b1f57-9f6a-4905-aeae-43a74c9cf4f5

import Definitions.hex_ba.hex_7c.Def_DynApproxIdx_Main_CommonParseSplit
import Theorems.hex_ff.hex_a5.Thm_DynApproxIdx_Main_lemma_7_1
import Theorems.hex_60.hex_8b.Thm_DynApproxIdx_Main_context_insensitive_fragment_cover
import Theorems.hex_4d.hex_fc.Thm_DynApproxIdx_Main_monotone_fragment_levels

open DynApproxIdx.Main PMEdits.Main

private abbrev Ix := ℕ × ℕ
private abbrev W := List ParseSymbol
private def positions (z : Ix) := List.range' z.1 (z.2-z.1)

private inductive Walk : ℕ → List Ix → ℕ → Prop
  | empty (n : ℕ) : Walk n [] n
  | cons {x : Ix} {tail : List Ix} {finish : ℕ} (more : x.1 < x.2) (next : Walk x.2 tail finish) :
      Walk x.1 (x::tail) finish

private theorem walk_props {a b : ℕ} {I : List Ix} (w : Walk a I b) :
    (∀ x∈I, x.1 < x.2) ∧ I.IsChain (fun x y => x.2=y.1) ∧
    (∀ x∈I.head?, x.1=a) ∧ (∀ x∈I.getLast?, x.2=b) ∧ (I=[] → a=b) := by
  induction w with
  | empty a => simp
  | @cons x tail fin positive next ih =>
    refine ⟨?_,?_,by simp,?_,by simp⟩
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact positive
      · exact ih.1 i m
    · cases tail with
      | nil => simp
      | cons q qs =>
        exact List.isChain_cons_cons.mpr ⟨(ih.2.2.1 q (by simp)).symm,ih.2.1⟩
    · cases tail with
      | nil => simpa using ih.2.2.2.2 rfl
      | cons q qs => simpa using ih.2.2.2.1

private theorem arrange (fuel : ℕ) (I : List Ix) (a b : ℕ) (ab : a ≤ b) (sz : I.length ≤ fuel)
    (bounds : ∀ i∈I, a ≤ i.1 ∧ i.1 < i.2 ∧ i.2 ≤ b)
    (whole : (I.flatMap positions).Perm (List.range' a (b-a))) :
    ∃ B, B.Perm I ∧ Walk a B b := by
  induction fuel generalizing I a b with
  | zero =>
    have nil : I=[] := by simpa using sz
    subst I
    have e := whole.length_eq
    simp at e
    obtain rfl : b=a := by omega
    exact ⟨[],List.Perm.refl _,Walk.empty _⟩
  | succ fuel ih =>
    by_cases nil : I=[]
    · subst I
      have e := whole.length_eq
      simp at e
      obtain rfl : b=a := by omega
      exact ⟨[],List.Perm.refl _,Walk.empty _⟩
    · obtain ⟨first,has⟩ := List.exists_mem_of_ne_nil I nil
      have hfirst := bounds first has
      have allPos : a∈List.range' a (b-a) := by apply List.mem_range'_1.mpr; omega
      obtain ⟨x,mem,aOwn⟩ := List.mem_flatMap.mp (whole.mem_iff.mpr allPos)
      have covered := List.mem_range'_1.mp aOwn
      have xb := bounds x mem
      have xa : x.1=a := by omega
      obtain ⟨p,q,pop⟩ := List.mem_iff_append.mp mem
      have moved : (x::(p++q)).Perm I := by rw [pop]; exact List.perm_middle.symm
      have rows := (moved.flatMap_right positions).trans whole
      have rjoin : positions x ++ List.range' x.2 (b-x.2)=List.range' a (b-a) := by
        simpa only [positions,xa,Nat.one_mul,show a+(x.2-a)=x.2 by omega,
          show x.2-a+(b-x.2)=b-a by omega] using
          (List.range'_append (s:=a) (m:=x.2-a) (n:=b-x.2) (step:=1))
      rw [←rjoin,List.flatMap_cons] at rows
      have suffix := (List.perm_append_left_iff _).mp rows
      have restBound (y : Ix) (m : y∈p++q) : x.2 ≤ y.1 ∧ y.1 < y.2 ∧ y.2 ≤ b := by
        have iMem := moved.mem_iff.mp (List.mem_cons_of_mem _ m)
        have yb := bounds y iMem
        have firstY : y.1∈positions y := by apply List.mem_range'_1.mpr; omega
        have belongs := List.mem_range'_1.mp (suffix.mem_iff.mp (List.mem_flatMap.mpr ⟨y,m,firstY⟩))
        exact ⟨belongs.1,yb.2⟩
      have n : (p++q).length ≤ fuel := by rw [pop] at sz; simp at *; omega
      obtain ⟨B,hB,walk⟩ := ih (p++q) x.2 b xb.2.2 n restBound suffix
      exact ⟨x::B,(hB.cons x).trans moved,xa ▸ Walk.cons xb.2.1 walk⟩

private theorem start_sorted (m : ℕ) (I : List Ix) (ok : IsIntervalPartition m I) :
    ∃ B, B.Perm I ∧ IsSortedPartition m B := by
  have coverage : (I.flatMap positions).Perm (List.range' 0 (m-0)) := by
    change (I.flatMap (fun x => List.range' x.1 (x.2-x.1))).Perm _
    simpa [List.range_eq_range'] using ok.2
  obtain ⟨B,perm,walk⟩ := arrange I.length I 0 m (by omega) le_rfl
    (fun i hi => ⟨by omega,ok.1 i hi⟩) coverage
  obtain ⟨pos,chain,head,last,nil⟩ := walk_props walk
  exact ⟨B,perm,pos,chain,head,last,fun h => (nil h).symm⟩

private theorem after_start (j : Ix) (xs : List Ix) (h : IsSortedDisjoint (j::xs)) :
    ∀ q∈xs, j.1 < q.1 := by
  induction xs generalizing j with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨valid,chain⟩ := h
    obtain ⟨step,rest⟩ := List.isChain_cons_cons.mp chain
    have next : j.1 < y.1 := (valid j (by simp)).trans_le step
    intro q inTail
    rcases List.mem_cons.mp inTail with rfl | m
    · exact next
    · exact next.trans (ih y ⟨fun z hz => valid z (List.mem_cons_of_mem _ hz),rest⟩ q m)

private theorem distinct (J : List Ix) (h : IsSortedDisjoint J) : J.Nodup := by
  induction J with
  | nil => simp
  | cons x xs ih =>
    apply List.nodup_cons.mpr
    refine ⟨fun bad => (Nat.lt_irrefl _) (after_start _ _ h x bad),ih ?_⟩
    exact ⟨fun j hj => h.1 _ (List.mem_cons_of_mem _ hj),h.2.tail⟩

private theorem tied_match (I B J : List Ix) (f : ℕ → ℕ → ℕ) (k d v : ℕ)
    (perm : B.Perm I) (top : ∀ i < k+1, f (I.getD i (0,0)).1 (I.getD i (0,0)).2=v)
    (size : k < I.length) (cost : d ≤ k) (nodup : J.Nodup)
    (plentiful : B.length ≤ (J.filter fun x => x∈B).length+d) :
    ∃ x∈J, x∈I ∧ f x.1 x.2=v := by
  let front := I.take (k+1)
  have common : ∃ x∈J, x∈front := by
    by_contra! no
    let intact := J.filter (fun x => x∈B)
    have sub : intact.toFinset ⊆ (I.drop (k+1)).toFinset := by
      intro x hx
      have item : x∈intact := by simpa using hx
      obtain ⟨xin,xb⟩ := List.mem_filter.mp item
      have xi : x∈I := perm.mem_iff.mp (by simpa using xb)
      have union : x∈front++I.drop (k+1) := by simpa [front] using xi
      exact List.mem_toFinset.mpr ((List.mem_append.mp union).resolve_left (no x xin))
    have cap := (Finset.card_le_card sub).trans (I.drop (k+1)).toFinset_card_le
    rw [List.toFinset_card_of_nodup (nodup.filter _),List.length_drop] at cap
    rw [perm.length_eq] at plentiful
    change I.length ≤ intact.length+d at plentiful
    change intact.length ≤ I.length-(k+1) at cap
    omega
  obtain ⟨x,inJ,inFront⟩ := common
  obtain ⟨ix,lt,e⟩ := List.mem_iff_getElem.mp inFront
  have above : ix < k+1 := by change ix < (I.take (k+1)).length at lt; simp at lt; omega
  have good : ix < I.length := by omega
  have eq : I[ix]=x := by simpa only [front,List.getElem_take] using e
  have hd := top ix above
  rw [←List.getElem_eq_getD (h:=good) (0,0),eq] at hd
  have memI : I[ix]∈I := List.getElem_mem _
  exact ⟨x,inJ,eq ▸ memI,hd⟩

private theorem intact (P X : List ℕ) (f : ℕ → ℕ → ℕ) (k v : ℕ) (I : List Ix)
    (part : IsBMRDOutput k P.length f I v) (cost : ed P X ≤ k) :
    ∃ (j t : Ix), j∈I ∧ f j.1 j.2=v ∧ j.1 < j.2 ∧ j.2 ≤ P.length ∧ t.1 < t.2 ∧ t.2 ≤ X.length ∧
      frag P j.1 j.2=frag X t.1 t.2 ∧
      ∀ q < ilen j, ed (frag P 0 (j.2-q)) (frag X 0 (t.2-q))+
         ed (frag P (j.2-q) P.length) (frag X (t.2-q) X.length)=ed P X := by
  obtain ⟨B,perm,srt⟩ := start_sorted _ _ part.1
  have large : ed P X < B.length := by rw [perm.length_eq]; exact cost.trans_lt part.2.1
  obtain ⟨J,T,eq,sJ,sT,inT,_,equal,preserved,split⟩ := lemma_7_1 P X B (ed P X) srt rfl large
  obtain ⟨j,jIn,memJ,atV⟩ := tied_match I B J f k (ed P X) v perm part.2.2.1 part.2.1 cost (distinct J sJ) preserved.2
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp jIn
  have ht : i < T.length := by simpa [←eq] using hi
  have posT : T[i]∈T := List.getElem_mem _
  have bound := part.1.1 j memJ
  refine ⟨j,T[i],memJ,atV,bound.1,bound.2,sT.1 _ posT,inT _ posT,?_,?_⟩
  · simpa only [e] using (equal i hi ht).symm
  · intro q low
    simpa only [e] using split i hi ht q (by simpa only [e] using low)

private theorem depth_le (w : W) (ops : List FragmentPass) : fragmentLevel w ops ≤ ops.length := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    rw [fragmentLevel]
    split
    · exact Nat.zero_le _
    · have r := ih (retainedFragment op w); simp; omega

private theorem vals (s : W) (p : ParseSymbol × ℕ) (hp : p∈parseRuns s) :
    0 < p.2 ∧ p.1∈s := by
  induction s with
  | nil => simp [parseRuns] at hp
  | cons x xs ih =>
    cases eq : parseRuns xs with
    | nil =>
      have ep : p=(x,1) := by simpa [parseRuns,eq] using hp
      simp [ep]
    | cons h tail =>
      obtain ⟨y,n⟩ := h
      by_cases xy : x=y
      · simp only [parseRuns,eq,if_pos xy,List.mem_cons] at hp
        rcases hp with rfl | m
        · simp
        · have e := ih (by simp [eq,m])
          exact ⟨e.1,List.mem_cons_of_mem _ e.2⟩
      · simp only [parseRuns,eq,if_neg xy] at hp
        rcases List.mem_cons.mp hp with rfl | prev
        · simp
        · have e := ih (by simpa [eq] using prev)
          exact ⟨e.1,List.mem_cons_of_mem _ e.2⟩

private def positive (s : W) := ∀ x∈s, 0 < x.spell.length

private theorem keep_positive (op : FragmentPass) (s : W) (all : positive s) : positive (op.apply s) := by
  cases op with
  | runs =>
    intro x h
    obtain ⟨row,mem,rfl⟩ := List.mem_map.mp h
    have e := vals _ _ mem
    simpa [ParseSymbol.spell] using Nat.mul_pos e.1 (all _ e.2)
  | half L =>
    induction s using halfLevel.induct L with
    | case1 => exact all
    | case2 x => exact all
    | case3 x y xs hit ih =>
      change positive (halfLevel L (x::y::xs))
      rw [halfLevel,if_pos hit]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · have ht := all x (by simp)
        simpa [ParseSymbol.spell] using Nat.add_pos_left ht y.spell.length
      · apply ih _ z rest
        intro z hz; apply all z; simp [hz]
    | case4 x y xs miss ih =>
      change positive (halfLevel L (x::y::xs))
      rw [halfLevel,if_neg miss]
      intro z hz
      rcases List.mem_cons.mp hz with rfl | rest
      · exact all _ (by simp)
      · apply ih _ z rest
        intro z hz; exact all _ (List.mem_cons_of_mem _ hz)

private theorem layer_pos (L : ℕ → W) (lv n : ℕ) (ops : List FragmentPass)
    (path : CompressionPath L lv ops) (base : positive (L lv)) (bound : n ≤ ops.length) :
    positive (L (lv+n)) := by
  induction ops generalizing lv n with
  | nil =>
    obtain rfl : n=0 := by simpa using bound
    exact base
  | cons op ops ih =>
    cases n with
    | zero => exact base
    | succ n =>
      have atNext : positive (L (lv+1)) := by rw [path.1]; exact keep_positive _ _ base
      have out := ih (lv+1) n path.2 atNext (by simp at bound;omega)
      simpa only [Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using out

private theorem vletters (P : List ℕ) : (fragmentSpelling (P.map ParseSymbol.letter)).length=P.length := by
  simp [fragmentSpelling,List.flatMap_map,ParseSymbol.spell]

private theorem letter_word (p : List ℕ) (l r : ℕ) (ok : l ≤ r) :
    p=p.take l++frag p l r++p.drop r := by
  have eq := List.take_append_drop (r-l) (p.drop l)
  rw [List.drop_drop,show l+(r-l)=r by omega] at eq
  rw [frag,List.append_assoc,eq,List.take_append_drop]

private theorem cover_location (layer : ℕ → W) (off : ℕ) (pre post : List FragmentPiece) (c : FragmentPiece)
    (h : CoverLocated layer off (pre++c::post)) :
    PieceLocated layer (off+(coverSpelling pre).length) c := by
  induction pre generalizing off with
  | nil => simpa [coverSpelling] using h.1
  | cons f fs ih =>
    simpa [coverSpelling,Nat.add_assoc] using ih _ h.2

private theorem end_of_first (L : ℕ → W) {p : FragmentPiece} {off : ℕ}
    (loc : PieceLocated L off p) : LayerTokenEnd (L p.level) p.symbol (off+p.symbol.spell.length) := by
  obtain ⟨pos,a,b,base,eq⟩ := loc
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  refine ⟨a,List.replicate n p.symbol++b,?_,by rw [eq]⟩
  simpa only [FragmentPiece.tokens,en,List.replicate_succ,List.append_assoc,List.cons_append] using base

theorem solution (P X A B : List ℕ) (k v : ℕ) (I : List (ℕ × ℕ))
    (ops : List FragmentPass) (PL TL : ℕ → List ParseSymbol)
    (part : IsBMRDOutput k P.length (patternLevelOracle P ops) I v) (cost : ed P X ≤ k)
    (pp : CompressionPath PL 0 ops) (tp : CompressionPath TL 0 ops)
    (p0 : PL 0=P.map ParseSymbol.letter) (t0 : TL 0=(A++X++B).map ParseSymbol.letter) :
    ∃ (sym : ParseSymbol) (l r l' r' p q : ℕ),
      (l,r)∈I ∧ patternLevelOracle P ops l r=v ∧
      l < p ∧ p ≤ r ∧ r ≤ P.length ∧ l' < q ∧ q ≤ r' ∧ r' ≤ X.length ∧
      frag P l r=frag X l' r' ∧ p-l=q-l' ∧
      LayerTokenEnd (PL v) sym p ∧ LayerTokenEnd (TL v) sym (A.length+q) ∧
      ed (frag P 0 p) (frag X 0 q) + ed (frag P p P.length) (frag X q X.length)=ed P X := by
  obtain ⟨j,t,jIn,atV,jp,je,tp',te,copied,optimal⟩ := intact P X _ k v I part cost
  let s := (frag P j.1 j.2).map ParseSymbol.letter
  have level : fragmentLevel s ops=v := by simpa [s,frag,patternLevelOracle,layerSlice] using atV
  have pLen : (frag P j.1 j.2).length=j.2-j.1 := by simp [frag]; omega
  have tLen : (frag X t.1 t.2).length=t.2-t.1 := by simp [frag]; omega
  have sameLen : j.2-j.1=t.2-t.1 := by rw [←pLen,←tLen,copied]
  have alive : s≠[] := by
    intro e
    have lengthEq := congrArg List.length e
    simp only [s,List.length_map,List.length_nil,pLen] at lengthEq
    omega
  obtain ⟨c,chosen,cAt⟩ := ((monotone_fragment_levels s [] [] ops).2 0).2 alive
  have cLv : c.level=v := by simpa [level] using cAt
  obtain ⟨pre,tail,shape⟩ := List.mem_iff_append.mp chosen
  obtain ⟨spell,valid⟩ := context_insensitive_fragment_cover 0 s ops
  have embedP : PL 0=(P.take j.1).map ParseSymbol.letter++s++(P.drop j.2).map ParseSymbol.letter := by
    rw [p0]
    simpa only [s,List.map_append] using congrArg (List.map ParseSymbol.letter) (letter_word P j.1 j.2 jp.le)
  have embedT : TL 0=(A++X.take t.1).map ParseSymbol.letter++s++(X.drop t.2++B).map ParseSymbol.letter := by
    rw [t0]
    have raw : A++X++B=(A++X.take t.1)++frag X t.1 t.2++(X.drop t.2++B) := by
      simpa only [List.append_assoc] using congrArg (fun w : List ℕ => A++w++B) (letter_word X t.1 t.2 tp'.le)
    simpa only [s,copied,List.map_append] using congrArg (List.map ParseSymbol.letter) raw
  have pLoc := (valid PL _ _ pp embedP).1
  have tLoc := (valid TL _ _ tp embedT).1
  rw [shape,vletters,List.length_take_of_le (jp.le.trans je)] at pLoc
  rw [shape,vletters,List.length_append,List.length_take_of_le (tp'.le.trans te)] at tLoc
  have pointP := cover_location PL _ _ _ _ pLoc
  have pointT := cover_location TL _ _ _ _ tLoc
  have np := end_of_first PL pointP
  have nt := end_of_first TL pointT
  rw [cLv] at np nt
  have vSmall : v ≤ ops.length := level ▸ depth_le s ops
  have leafOk : positive (PL 0) := by
    rw [p0]
    intro x h
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact Nat.zero_lt_succ 0
  have good : positive (PL v) := by simpa using layer_pos PL 0 v ops pp leafOk vSmall
  have cPos : 0 < c.symbol.spell.length := good _ (by obtain ⟨p,q,e,_⟩ := np;rw [e];simp)
  let d := (coverSpelling pre).length+c.symbol.spell.length
  have dpos : 0 < d := by dsimp [d]; omega
  have dmax : d ≤ j.2-j.1 := by
    have nonzero := pointP.1
    obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt nonzero)
    have one : c.symbol.spell.length ≤ (fragmentSpelling c.tokens).length := by
      simp only [FragmentPiece.tokens,en,List.replicate_succ,fragmentSpelling,List.flatMap_cons,List.length_append]
      omega
    have lengthEq := congrArg List.length spell
    rw [shape,vletters,pLen] at lengthEq
    simp only [coverSpelling,List.flatMap_append,List.flatMap_cons,List.length_append] at lengthEq
    change (coverSpelling pre).length+((fragmentSpelling c.tokens).length+(coverSpelling tail).length)=_ at lengthEq
    dsimp only [d]; omega
  have hq : ilen j-d < ilen j := by dsimp [ilen] at *; omega
  have opt := optimal (ilen j-d) hq
  have endP : j.2-(ilen j-d)=j.1+d := by dsimp [ilen]; omega
  have endT : t.2-(ilen j-d)=t.1+d := by dsimp [ilen]; omega
  rw [endP,endT] at opt
  exact ⟨c.symbol,j.1,j.2,t.1,t.2,j.1+d,t.1+d,jIn,atV,
    by omega,by omega,je,by omega,by omega,te,copied,by omega,
    by simpa only [d,Nat.add_assoc] using np,
    by simpa only [d,Nat.add_assoc] using nt,opt⟩
