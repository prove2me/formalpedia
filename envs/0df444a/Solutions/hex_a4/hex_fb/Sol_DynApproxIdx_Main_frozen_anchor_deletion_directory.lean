-- Prove2me | solution 1 for DynApproxIdx.Main.frozen_anchor_deletion_directory
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:35:39.971518+00:00
-- url     : https://prove2.me/submissions/e1395b0f-d9de-4ce8-8145-986c179f3ec7

import Definitions.hex_15.hex_c6.Def_DynApproxIdx_Main_FrozenAnchorDirectory
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.FrozenAnchorCoordinates DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.FrozenAnchorDirectory DynApproxIdx.Main.TerminalPrefixSearch
variable {α β : Type} {o : Ops α β}
private theorem cache {h : ℕ} {t : Tree α β} (ok : Good o h t) :
    t.height=h ∧ t.count=t.contents.length ∧ 2^h ≤ t.count ∧ t.count ≤ 3^h := by
  induction ok with
  | leaf => simp [tip,DynApproxIdx.Main.MeasuredSequence.Tree.height,Tree.count,Tree.contents]
  | @two n a b va vb ia ib =>
    change a.height+1=n+1 ∧ a.count+b.count=(a.contents++b.contents).length ∧
      2^(n+1) ≤ a.count+b.count ∧ a.count+b.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega
  | @three n a b c va vb vc ia ib ic =>
    change a.height+1=n+1 ∧ a.count+b.count+c.count=(a.contents++b.contents++c.contents).length ∧
      2^(n+1) ≤ a.count+b.count+c.count ∧ a.count+b.count+c.count ≤ 3^(n+1)
    simp only [List.length_append,pow_succ];omega

private theorem mass_cons (g : Gap) (gs : List Gap) : mass (g::gs)=g.delta+mass gs := by simp [mass]
private theorem mass_append (a b : List Gap) : mass (a++b)=mass a+mass b := by simp [mass]
private theorem observed_append (x : ℕ) (a b : List Gap) :
    observed x (a++b)=observed x a++observed (x+mass a) b := by
  induction a generalizing x with
  | nil => simp [observed,mass]
  | cons g a ih => simp [observed,ih,mass_cons,Nat.add_assoc]

private theorem observed_length (x : ℕ) (g : List Gap) : (observed x g).length=g.length := by
  induction g generalizing x with
  | nil => rfl
  | cons g gs ih => simp [observed,ih]

private theorem measure_sum (h : ℕ) (t : Node) (good : Good operations h t) : t.measure.1=mass t.contents := by
  induction good with
  | leaf g => simp [tip,Tree.measure,Tree.contents,operations,mass]
  | @two h a b ga gb ia ib =>
    change a.measure.1+b.measure.1=mass (a.contents++b.contents);rw [ia,ib,mass_append]
  | @three h a b c ga gb gc ia ib ic =>
    change a.measure.1+b.measure.1+c.measure.1=mass (a.contents++b.contents++c.contents);rw [ia,ib,ic,mass_append,mass_append]

private theorem ordinal (h : ℕ) (t : Node) (good : Good operations h t) (off rank : ℕ) (valid : rank< t.count) :
    (readTree off rank t).1=(observed off t.contents)[rank]'(by rw [observed_length,←(cache good).2.1];exact valid) ∧
    (readTree off rank t).2=h+1 := by
  induction good generalizing off rank with
  | leaf g =>
    have zero : rank=0 := by change rank<1 at valid;omega
    simp [zero,readTree,tip,Tree.contents,observed]
  | @two h a b ga gb ia ib =>
    change rank< a.count+b.count at valid
    have ca : a.count=a.contents.length := (cache ga).2.1
    have ma:=measure_sum h a ga
    have l : (observed off a.contents).length=a.count := by rw [observed_length,ca]
    simp only [pair,readTree,Tree.contents,observed_append,ma]
    by_cases small : rank< a.count
    · have h : rank<(observed off a.contents).length := by omega
      rw [if_pos small,List.getElem_append_left h]
      obtain ⟨eq,c⟩:=ia off rank small
      simp [eq,c]
    · have h : (observed off a.contents).length≤ rank := by omega
      rw [if_neg small,List.getElem_append_right h]
      obtain ⟨eq,c⟩:=ib (off+mass a.contents) (rank-a.count) (by omega)
      simp [eq,c,l]
  | @three h a b c ga gb gc ia ib ic =>
    change rank< a.count+b.count+c.count at valid
    have ca : a.count=a.contents.length := (cache ga).2.1
    have cb : b.count=b.contents.length := (cache gb).2.1
    have ma:=measure_sum h a ga
    have mb:=measure_sum h b gb
    have la : (observed off a.contents).length=a.count := by rw [observed_length,ca]
    have lb : (observed (off+mass a.contents) b.contents).length=b.count := by rw [observed_length,cb]
    simp only [triple,readTree,Tree.contents,List.append_assoc,observed_append,ma,mb]
    by_cases small : rank< a.count
    · have h : rank<(observed off a.contents).length := by omega
      rw [if_pos small,List.getElem_append_left h]
      obtain ⟨eq,c⟩:=ia off rank small;simp [eq,c]
    · have h : (observed off a.contents).length≤ rank := by omega
      rw [if_neg small,List.getElem_append_right h]
      by_cases mid : rank< a.count+b.count
      · have hb : rank-(observed off a.contents).length<(observed (off+mass a.contents) b.contents).length := by omega
        rw [if_pos mid,List.getElem_append_left hb]
        obtain ⟨eq,c⟩:=ib (off+mass a.contents) (rank-a.count) (by omega);simp [eq,c,la]
      · have hb : (observed (off+mass a.contents) b.contents).length≤ rank-(observed off a.contents).length := by omega
        rw [if_neg mid,List.getElem_append_right hb]
        obtain ⟨eq,cost⟩:=ic (off+mass a.contents+mass b.contents) (rank-(a.count+b.count)) (by omega)
        simp only [eq,cost,la,lb,Nat.sub_sub,true_and]

private theorem ordered_coords (off : ℕ) (gs : List Gap) :
    (∀ x∈observed off gs,off≤x.1) ∧ (observed off gs).Pairwise (fun a b=>a.1≤b.1) := by
  induction gs generalizing off with
  | nil => simp [observed]
  | cons g gs ih =>
    obtain ⟨base,sort⟩:=ih (off+g.delta)
    constructor
    · intro x mem
      change x∈(off+g.delta,g.alive)::observed (off+g.delta) gs at mem
      rcases List.mem_cons.mp mem with rfl|tail
      · simp
      · have :=base _ tail;omega
    · exact List.pairwise_cons.mpr ⟨base,sort⟩

private theorem seek_spec (fuel lo len target : ℕ) (probe : ℕ → Bool)
    (cap : len < 2^fuel) (low : lo ≤ target) (hi : target ≤ lo+len)
    (ordered : ∀ i, lo ≤ i → i<lo+len → (probe i = true ↔ target ≤ i)) :
    (seek fuel lo len probe).1=target ∧ (seek fuel lo len probe).2.length ≤ fuel ∧
      ∀ i : ℕ, i ∈ (seek fuel lo len probe).2 → lo ≤ i ∧ i < lo + len := by
  induction fuel generalizing lo len with
  | zero =>
    have : len=0 := by simpa using cap
    subst len
    simp [seek,show lo=target by omega]
  | succ f ih =>
    cases len with
    | zero => simp [seek,show lo=target by omega]
    | succ d =>
      let half := (d+1)/2
      let j := lo+half
      have l : lo≤j := by dsimp [j];omega
      have h : j<lo+(d+1) := by dsimp [j,half];omega
      have rest : j+1+(d-half) = lo+(d+1) := by dsimp [j,half];omega
      rw [pow_succ] at cap
      change ((if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).1 = target ∧
        (j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2).length ≤ f+1 ∧ _)
      by_cases b : probe j
      · have cond := (ordered j l h).mp b
        obtain ⟨eq,count,frame⟩ := ih lo half (by dsimp [half]; omega) low cond
          (fun i a b => ordered i a (by omega))
        refine ⟨by simpa [b] using eq,by simpa [b] using count,?_⟩
        intro i mem
        change i∈j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2 at mem
        simp only [b,ite_true,List.mem_cons] at mem
        rcases mem with rfl|m
        · exact ⟨l,h⟩
        · exact ⟨(frame _ m).1,((frame _ m).2).trans h⟩
      · have cond : ¬target≤j := fun e => b ((ordered j l h).mpr e)
        obtain ⟨eq,count,frame⟩ := ih (j+1) (d-half) (by dsimp [half];omega) (by omega) (by omega)
          (fun i a b => ordered i (by omega) (by omega))
        refine ⟨by simpa [b] using eq,by simpa [b] using count,?_⟩
        intro i mem
        change i∈j::(if probe j then seek f lo half probe else seek f (j+1) (d-half) probe).2 at mem
        simp only [b,List.mem_cons] at mem
        rcases mem with rfl|m
        · exact ⟨l,h⟩
        · obtain ⟨a,b⟩ := frame _ m;omega



private def countLive (g : List Gap) := g.countP Gap.alive
private theorem alive_sum (t : Node) (h : ℕ) (g : Good operations h t) : t.measure.2=countLive t.contents := by
  induction g with
  | leaf x => cases e : x.alive <;> simp [tip,Tree.measure,Tree.contents,operations,countLive,e]
  | @two h a b ga gb ia ib =>
    change a.measure.2+b.measure.2=countLive (a.contents++b.contents)
    simp [ia,ib,countLive]
  | @three h a b c ga gb gc ia ib ic =>
    change a.measure.2+b.measure.2+c.measure.2=countLive (a.contents++b.contents++c.contents)
    simp [ia,ib,ic,countLive,Nat.add_assoc]

private theorem alive_yes (g : List Gap) : 0<countLive g ↔ g.findIdx Gap.alive<g.length := by
  rw [List.findIdx_lt_length]
  change 0<g.countP Gap.alive ↔ _
  exact List.countP_pos_iff

private theorem first_ok (h : ℕ) (t : Node) (good : Good operations h t) :
    (firstTree t).1=t.contents.findIdx Gap.alive ∧ (firstTree t).2=h+1 := by
  induction good with
  | leaf x => cases eq : x.alive <;> simp [firstTree,tip,Tree.contents,List.findIdx_cons,eq]
  | @two h a b ga gb ia ib =>
    have ca:=(cache ga).2.1
    simp only [pair,firstTree,Tree.contents,List.findIdx_append,alive_sum a h ga,alive_yes]
    by_cases active : a.contents.findIdx Gap.alive<a.contents.length
    · simp [active,ia]
    · simp [active,ib,ca,Nat.add_comm]
  | @three h a b c ga gb gc ia ib ic =>
    have ca:=(cache ga).2.1 
    have cb:=(cache gb).2.1
    simp only [triple,firstTree,Tree.contents,List.append_assoc,List.findIdx_append,alive_sum a h ga,alive_sum b h gb,alive_yes]
    by_cases A : a.contents.findIdx Gap.alive<a.contents.length
    · simp [A,ia]
    · by_cases B : b.contents.findIdx Gap.alive<b.contents.length
      · simp [A,B,ib,ca,Nat.add_comm]
      · simp [A,B,ic,ca,cb,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem store_count (s : Store) (g : Sound operations s) : count s=(flatten s).length := by
  cases s with
  | none=>rfl
  | some t=>simpa [count,flatten] using (cache (g t rfl)).2.1
private theorem stored_first (s : Store) (g : Sound operations s) :
    (first s).1=(flatten s).findIdx Gap.alive ∧ (first s).2≤levels s+1 := by
  cases s with
  | none=>simp [first,flatten,levels]
  | some t=>
    obtain ⟨eq,c⟩:=first_ok _ t (g t rfl)
    simp [first,flatten,levels,eq,c]

private theorem coord_read (s : Store) (g : Sound operations s) (q : ℕ) (valid : q<(flatten s).length) :
    (FrozenAnchorCoordinates.read s q).1=(observed 0 (flatten s))[q]'(by simpa only [observed_length] using valid) ∧
    (FrozenAnchorCoordinates.read s q).2=levels s+1 := by
  cases s with
  | none=>simp [flatten] at valid
  | some t=>
    have cnt:=(cache (g t rfl)).2.1
    have fq : q<t.contents.length := by simpa [flatten] using valid
    simpa [FrozenAnchorCoordinates.read,flatten,levels] using ordinal t.height t (g t rfl) 0 q (by omega)

private theorem store_height (s : Store) (ok : Sound operations s) (N : ℕ) (cap : (flatten s).length≤N) : levels s≤Nat.clog 2 (N+1) := by
  cases s with
  | none=>simp [levels]
  | some t=>
    have data:=cache (ok t rfl)
    simp [flatten] at cap
    change t.height≤_
    by_contra! h
    have grow:=Nat.pow_lt_pow_right (by decide : 1<2) h
    have cover:=Nat.le_pow_clog (by decide : 1<2) (N+1)
    omega

private theorem threshold (xs : List (ℕ×Bool)) (sorted : xs.Pairwise (fun a b=>a.1≤b.1))
    (p j : ℕ) (valid : j<xs.length) :
    p≤xs[j].1 ↔ xs.findIdx (fun d=>decide (p≤d.1))≤j := by
  let f:=fun d : ℕ×Bool=>decide (p≤d.1)
  let k:=xs.findIdx f
  change _ ↔ k≤j
  by_cases found : k<xs.length
  · have eq:=(List.findIdx_eq found).mp (rfl : xs.findIdx f=k)
    have yes : p≤xs[k].1 := of_decide_eq_true eq.1
    constructor
    · intro hi
      by_contra! before
      have fail:=eq.2 j before
      simp [f,hi] at fail
    · intro le
      rcases le.eq_or_lt with same|strict
      · simpa only [same] using yes
      · exact yes.trans (sorted.rel_get_of_lt (a:=⟨k,found⟩) (b:=⟨j,valid⟩) strict)
  · have full : k=xs.length := by have le:=List.findIdx_le_length (xs:=xs) (p:=f);omega
    have none:=(List.findIdx_eq_length.mp full) xs[j] (by simp)
    simp [f] at none
    omega

private theorem lower_ok (s : Store) (ok : Sound operations s) (center : ℕ) :
    let coords:=observed 0 (flatten s)
    (lower s center).1=coords.findIdx (fun v=>decide (center≤v.1)) ∧ (lower s center).2.length≤Nat.clog 2 (count s+1) := by
  let xs:=observed 0 (flatten s)
  let target:=xs.findIdx (fun d=>decide (center≤d.1))
  have sz : xs.length=count s := (observed_length ..).trans (store_count s ok).symm
  have high : target≤0+count s := by simpa [target,←sz] using (List.findIdx_le_length (xs:=xs) (p:=fun d=>decide (center≤d.1)))
  have cap : count s<2^Nat.clog 2 (count s+1) := (Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)
  have f:=seek_spec (Nat.clog 2 (count s+1)) 0 (count s) target (fun i=>decide (center≤(FrozenAnchorCoordinates.read s i).1.1)) cap (by omega) high
    (by intro i _ valid
        simp only [Nat.zero_add] at valid
        have ix : i<(flatten s).length := by rwa [←store_count s ok]
        rw [(coord_read s ok i ix).1,decide_eq_true_eq]
        exact threshold xs (ordered_coords ..).2 center i (by omega))
  exact ⟨f.1,f.2.1⟩

private theorem flags (off : ℕ) (g : List Gap) : (observed off g).map Prod.snd=g.map Gap.alive := by
  induction g generalizing off with
  | nil=>rfl
  | cons g gs ih=>simp [observed,ih]

private theorem located_index (xs : List (ℕ×Bool)) (sorted : xs.Pairwise (fun a b=>a.1≤b.1))
    (p : ℕ) :
    let k:=xs.findIdx (fun d=>decide (p≤d.1))
    let q:=k+(xs.drop k).findIdx Prod.snd
    (∀ valid : q<xs.length, xs[q].2=true ∧ p≤xs[q].1) ∧
    ∀ j (jv : j<xs.length), xs[j]=(p,true) → q≤j ∧ ∃ qv : q<xs.length,xs[q]=(p,true) := by
  intro k q
  have kb : k≤xs.length := List.findIdx_le_length
  have firstAt (valid : q<xs.length) : xs[q].2=true ∧ p≤xs[q].1 := by
    have inside : (xs.drop k).findIdx Prod.snd<(xs.drop k).length := by simp [q] at valid ⊢;omega
    have bit:=((List.findIdx_eq inside).mp (rfl : (xs.drop k).findIdx Prod.snd=_)).1
    rw [List.getElem_drop] at bit
    exact ⟨bit,(threshold xs sorted p q valid).2 (by dsimp [q];omega)⟩
  refine ⟨firstAt,?_⟩
  intro j jv present
  have bound : k≤j := (threshold xs sorted p j jv).1 (by simp [present])
  have qj : q≤j := by
    by_contra! less
    have missed : j-k<(xs.drop k).findIdx Prod.snd := by dsimp [q] at less;omega
    have no:=List.not_of_lt_findIdx missed
    have absurdity : true=false := by simpa only [List.getElem_drop,Nat.add_sub_of_le bound,present] using no
    contradiction
  have valid : q<xs.length := by omega
  have ⟨bit,lo⟩:=firstAt valid
  refine ⟨qj,valid,Prod.ext ?_ bit⟩
  rcases qj.eq_or_lt with same|small
  · simp only [same,present]
  · have le:=sorted.rel_get_of_lt (a:=⟨q,valid⟩) (b:=⟨j,jv⟩) small
    change xs[q].1≤xs[j].1 at le
    rw [present] at le;omega

private def summary (xs : List Gap) : ℕ×ℕ := (mass xs,countLive xs)
private theorem divide_info (s : Store) (ok : Sound operations s) (k : ℕ) :
    let t:=(divide operations s k).2
    Sound operations t ∧ flatten t=(flatten s).drop k ∧
    (s.map (fun x=>splitCost operations x k)).getD 0≤4*(levels s+1)^2 := by
  cases s with
  | none=>simp [divide,flatten,Sound,levels]
  | some t=>
    have spec:=measured_sequence_splice Gap (ℕ×ℕ) operations summary
      (fun x=>by cases h : x.alive <;> simp [summary,mass,countLive,operations,h])
      (fun a b=>by simp [summary,mass,countLive,operations])
    have split:=(spec.2 _ _ (ok t rfl)).2.2.2.2.2 k
    simpa [divide,flatten,levels] using And.intro split.2.1 (And.intro split.2.2.2.1 split.2.2.2.2)

private theorem locate_ok (s : Store) (g : Sound operations s) (center : ℕ) :
    let xs:=observed 0 (flatten s)
    let z:=locate s center
    (∀ id∈z.1, xs[id]?=some (center,true) ∧ ∀ j, xs[j]?=some (center,true) → id≤j) ∧
    (z.1.isSome=true ↔ (center,true)∈xs) ∧ z.2≤7*(Nat.clog 2 (count s+1)+1)^2 := by
  intro xs z
  let k:=(lower s center).1
  let right:=(divide operations s k).2
  let q:=k+(first right).1
  have sz : xs.length=count s := (observed_length ..).trans (store_count s g).symm
  obtain ⟨low,probes⟩:=lower_ok s g center
  change k=xs.findIdx (fun v=>decide (center≤v.1)) at low
  obtain ⟨good,seq,sp⟩:=divide_info s g k
  change Sound operations right at good
  change flatten right=_ at seq
  obtain ⟨f,fc⟩:=stored_first right good
  have flagsEq : ((xs.drop k).map Prod.snd)=(((flatten s).drop k).map Gap.alive) := by
    simp only [List.map_drop,xs,flags]
  have firstAt : (first right).1=(xs.drop k).findIdx Prod.snd := by
    rw [f,seq]
    have eq:=congrArg (fun ys : List Bool=>ys.findIdx id) flagsEq
    simpa only [List.findIdx_map,Function.id_comp] using eq.symm
  have facts:=located_index xs (ordered_coords ..).2 center
  change _ ∧ _ at facts
  rw [←low,←firstAt] at facts
  change (∀ valid : q<xs.length,xs[q].2=true ∧ center≤xs[q].1) ∧ (∀ j (jv : j<xs.length),xs[j]=(center,true) → q≤j ∧ ∃ qv : q<xs.length,xs[q]=(center,true)) at facts
  let work:=(lower s center).2.length*(levels s+1)+(s.map (fun t=>splitCost operations t k)).getD 0+(first right).2
  let h:=Nat.clog 2 (count s+1)
  have lh:=store_height s g (count s) (by rw [store_count s g])
  have rh:=store_height right good (count s) (by rw [seq,store_count s g,List.length_drop];omega)
  have total : work+(levels s+1)≤7*(h+1)^2 := by
    have s1 : (lower s center).2.length*(levels s+1)≤h*(h+1) := Nat.mul_le_mul probes (Nat.add_le_add_right lh 1)
    have s2 : 4*(levels s+1)^2≤4*(h+1)^2 := by gcongr
    have s3 : (first right).2≤h+1 := fc.trans (Nat.add_le_add_right rh 1)
    dsimp only [work];nlinarith
  by_cases valid : q<count s
  · have qv : q<xs.length := by omega
    let pos:=FrozenAnchorCoordinates.read s q
    obtain ⟨location,time⟩:=coord_read s g q (by rw [←store_count s g];exact valid)
    change pos.1=xs[q] at location
    change pos.2=levels s+1 at time
    have eval : z=(if pos.1.1=center then some q else none,work+pos.2) := by change (if q<count s then _ else _)=_;rw [if_pos valid]
    rw [eval]
    by_cases hit : pos.1.1=center
    · have hp : xs[q]=(center,true) := Prod.ext (by rw [←location];exact hit) (facts.1 qv).1
      have mem : (center,true)∈xs := by rw [←hp];simp
      rw [if_pos hit]
      refine ⟨?_,by simp [mem],by simpa only [time] using total⟩
      intro id inside
      obtain rfl:=Option.mem_some_iff.mp inside
      refine ⟨by simp [qv,hp],?_⟩
      intro j matchAt
      have jv : j<xs.length := (List.getElem?_eq_some_iff.mp matchAt).choose
      exact (facts.2 j jv (by simpa [jv] using matchAt)).1
    · have absent : (center,true)∉xs := by
        intro mem
        obtain ⟨j,jv,eq⟩:=List.mem_iff_getElem.mp mem
        have hq:=(facts.2 j jv eq).2.choose_spec
        apply hit
        rw [location,hq]
      rw [if_neg hit]
      exact ⟨by simp,by simp [absent],by simpa only [time] using total⟩
  · have eval : z=(none,work) := by change (if q<count s then _ else _)=_;rw [if_neg valid]
    have absent : (center,true)∉xs := by
      intro mem
      obtain ⟨j,jv,eq⟩:=List.mem_iff_getElem.mp mem
      have bound:=(facts.2 j jv eq).1
      omega
    rw [eval]
    exact ⟨by simp,by simp [absent],(Nat.le_add_right work _).trans total⟩

private theorem cleared (t : Node) (h : ℕ) (g : Good operations h t) (q : ℕ) (valid : q<t.count) :
    let z:=clearTree q t
    let row:=t.contents[q]'(by rw [←(cache g).2.1];exact valid)
    Good operations h z.1 ∧ z.1.contents=t.contents.set q ⟨row.delta,false⟩ ∧ z.2=h+1 := by
  induction g generalizing q with
  | leaf x =>
    have zero : q=0 := by change q<1 at valid;omega
    subst q
    exact ⟨Good.leaf _,rfl,rfl⟩
  | @two h a b ga gb ia ib =>
    change q<a.count+b.count at valid
    have ca:=(cache ga).2.1
    simp only [pair,clearTree,Tree.contents]
    by_cases low : q<a.count
    · obtain ⟨g,e,c⟩:=ia q low
      have hit : q<a.contents.length := by omega
      rw [if_pos low,List.getElem_append_left hit,List.set_append_left _ _ hit]
      exact ⟨Good.two g gb,by simp [Tree.contents,e],by omega⟩
    · obtain ⟨g,e,c⟩:=ib (q-a.count) (by omega)
      have hi : a.contents.length≤q := by omega
      simp only [if_neg low,List.getElem_append_right hi,List.set_append_right _ _ hi,←ca]
      exact ⟨Good.two ga g,by simp [Tree.contents,e],by omega⟩
  | @three h a b c ga gb gc ia ib ic =>
    change q<a.count+b.count+c.count at valid
    have ca:=(cache ga).2.1
    have cb:=(cache gb).2.1
    simp only [triple,clearTree,Tree.contents,List.append_assoc]
    by_cases left : q<a.count
    · obtain ⟨g,e,cost⟩:=ia q left
      have hit : q<a.contents.length := by omega
      rw [if_pos left,List.getElem_append_left hit,List.set_append_left _ _ hit]
      exact ⟨Good.three g gb gc,by simp [Tree.contents,e,List.append_assoc],by omega⟩
    · have aEnd : a.contents.length≤q := by omega
      simp only [if_neg left,List.getElem_append_right aEnd,List.set_append_right _ _ aEnd,←ca]
      by_cases mid : q<a.count+b.count
      · obtain ⟨g,e,cost⟩:=ib (q-a.count) (by omega)
        have hit : q-a.count<b.contents.length := by omega
        rw [if_pos mid,List.getElem_append_left hit,List.set_append_left _ _ hit]
        exact ⟨Good.three ga g gc,by simp [Tree.contents,e,List.append_assoc],by omega⟩
      · obtain ⟨g,e,cost⟩:=ic (q-(a.count+b.count)) (by omega)
        have hi : b.contents.length≤q-a.count := by omega
        simp only [if_neg mid,List.getElem_append_right hi,List.set_append_right _ _ hi,←cb,Nat.sub_sub]
        exact ⟨Good.three ga gb g,by simp [Tree.contents,e,List.append_assoc],by omega⟩

private theorem update_coords (g : List Gap) (off j : ℕ) (valid : j<g.length) :
    observed off (g.set j ⟨g[j].delta,false⟩)=(observed off g).set j ((observed off g)[j]'(by simpa only [observed_length] using valid)|>.1,false) := by
  induction g generalizing off j with
  | nil=>simp at valid
  | cons x xs ih=>
    cases j with
    | zero=>rfl
    | succ j=>
      have hv : j<xs.length := by simpa using valid
      simp only [List.set_cons_succ,List.getElem_cons_succ,observed]
      exact congrArg ((off+x.delta,x.alive)::·) (ih (off+x.delta) j hv)

private def finishErase (s : Store) (r : Option ℕ×ℕ) : Store×Option ℕ×ℕ :=
  match s,r.1 with
  | some t,some id=>let y:=clearTree id t;(some y.1,some id,r.2+y.2)
  | _,_ =>(s,none,r.2)

theorem solution (s : Store) (ok : Sound operations s) (center : ℕ) :
    let old:=observed 0 (flatten s)
    let result:=erase s center
    let found:=result.2.1
    Sound operations result.1 ∧ levels result.1=levels s ∧
    (found.isSome=true ↔ (center,true)∈old) ∧
    (∀ id∈found, old[id]?=some (center,true) ∧ ∀ j,old[j]?=some (center,true) → id≤j) ∧
    observed 0 (flatten result.1)=found.elim old (fun i=>old.set i (center,false)) ∧
    result.2.2≤8*(Nat.clog 2 (count s+1)+1)^2 := by
  intro old result found
  let z:=locate s center
  obtain ⟨key,existsH,bound⟩:=locate_ok s ok center
  change (∀ i∈z.1,_) at key
  change (z.1.isSome=true ↔ (center,true)∈old) at existsH
  change z.2≤_ at bound
  dsimp only [found]
  have expose : result=finishErase s z := rfl
  change (∀ i∈z.1,old[i]?=some (center,true) ∧ ∀ j,old[j]?=some (center,true) → i≤j) at key
  cases hx : z.1 with
  | none =>
    have eq : result=(s,none,z.2) := by rw [expose];cases s <;> simp [finishErase,hx]
    rw [eq]
    rw [hx] at key existsH
    exact ⟨ok,rfl,existsH,key,rfl,by nlinarith⟩
  | some id =>
    obtain ⟨before,_⟩:=key id hx
    have iv : id<old.length := (List.getElem?_eq_some_iff.mp before).choose
    have exactRow : old[id]=(center,true) := by simpa [iv] using before
    have populated : ∃ t,s=some t := by
      cases eq : s with
      | none=>simp [old,eq,flatten,observed] at iv
      | some t=>exact ⟨t,rfl⟩
    obtain ⟨t,hs⟩:=populated
    have gt : Good operations t.height t := ok t hs
    have coordinates : old=observed 0 t.contents := by simp [old,hs,flatten]
    have size : old.length=t.count := by rw [coordinates,observed_length,←(cache gt).2.1]
    obtain ⟨bal,seq,cost⟩:=cleared t t.height gt id (by omega)
    let y:=clearTree id t
    have upd : result=(some y.1,some id,z.2+y.2) := by rw [expose];simp [hs,finishErase,hx,y]
    rw [upd]
    rw [hx] at key existsH
    have sameH:=(cache bal).1
    have hh:=store_height s ok (count s) (by rw [store_count s ok])
    change y.1.height=t.height at sameH
    refine ⟨?_,?_,existsH,key,?_,?_⟩
    · intro w inside;obtain rfl:=Option.mem_some_iff.mp inside;rw [sameH];exact bal
    · change y.1.height=levels s
      rw [hs];exact sameH
    · change observed 0 (flatten (some y.1))=old.set id (center,false)
      have iv' : id<t.contents.length := by have :=(cache gt).2.1;omega
      change y.1.contents=_ at seq
      have flat : flatten (some y.1)=y.1.contents := by simp [flatten]
      rw [flat,seq]
      have validOld : id<(observed 0 t.contents).length := by simpa only [observed_length] using iv'
      have entry : (observed 0 t.contents)[id]?=some (center,true) := by rw [←coordinates];exact before
      have atRow : (observed 0 t.contents)[id]=(center,true) := by simpa only [List.getElem?_eq_getElem validOld,Option.some.injEq] using entry
      have apply:=update_coords t.contents 0 id iv'
      simpa only [atRow,coordinates] using apply
    · have ht : levels s=t.height := by rw [hs];rfl
      have maxH : t.height≤Nat.clog 2 (count s+1) := by rwa [ht] at hh
      change z.2+y.2≤_
      change y.2=t.height+1 at cost
      nlinarith
