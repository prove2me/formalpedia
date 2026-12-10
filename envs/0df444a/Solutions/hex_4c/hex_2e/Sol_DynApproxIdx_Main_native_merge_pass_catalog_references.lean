-- Prove2me | solution 1 for DynApproxIdx.Main.native_merge_pass_catalog_references
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:39:42.299481+00:00
-- url     : https://prove2.me/submissions/950b3e17-0960-4d01-b44d-3f02ac620083

import Definitions.hex_e6.hex_3f.Def_DynApproxIdx_Main_NativeCatalogSortPass
import Theorems.hex_95.hex_b2.Thm_DynApproxIdx_Main_native_merge_sorted_catalog_references
open DynBrooks DynApproxIdx.Main RangeTree.RAM NativeNumericFormation NativeMergeCatalog NativeCatalogSortPass
open RangeTree.RAM.Expr (reg)
set_option maxHeartbeats 4200000

private theorem keep (s : NatState) (p v j : ℕ) (h : j≠p) : (s.put p v).mem j=s.mem j := by
  simp [NatState.put,Function.update_of_ne h]
private theorem atReg {R r v : ℕ} (s : NatState) (lo : r < 64) (fit : v < R) (eq : s.mem r=v) : (reg r).small R s.mem :=
  ⟨.inl lo,eq.trans_lt fit⟩
private theorem setVal {R r v : ℕ} {e : Expr} (s : NatState) (h : e.small R s.mem) (eq : e.eval s.mem=v) :
    BEval R (.set r e) s 1 (s.put r v) := by rw [←eq];exact .set h
private theorem loadSlot (m : Model) (j w : ℕ) (s : NatState) (lo : 128 ≤ m.g) (space : m.g+18 < m.R)
    (idx : j < 18) (gp : s.mem 6=m.g) (word : s.mem (m.g+j)=w) (fit : w < m.R) :
    (NativeRopePrefix.value j).small m.R s.mem ∧ (NativeRopePrefix.value j).eval s.mem=w := by
  have p : (NativeRopePrefix.slot j).eval s.mem=m.g+j := by change s.mem 6+j=m.g+j;rw [gp]
  refine ⟨⟨⟨atReg s (by decide) (by omega) gp,by change j < m.R;omega⟩,?_,?_⟩,?_⟩
  · rw [p];exact .inr (by omega)
  · rw [p,word];exact fit
  · change s.mem ((NativeRopePrefix.slot j).eval s.mem)=w;rw [p,word]
private theorem saveSlot (m : Model) (j w : ℕ) (e : Expr) (s : NatState) (lo : 128 ≤ m.g) (space : m.g+18 < m.R)
    (idx : j < 18) (gp : s.mem 6=m.g) (small : e.small m.R s.mem) (value : e.eval s.mem=w) :
    BEval m.R (NativeRopePrefix.put j e) s 1 (s.put (m.g+j) w) := by
  have p : (NativeRopePrefix.slot j).eval s.mem=m.g+j := by change s.mem 6+j=m.g+j;rw [gp]
  have cap : (NativeRopePrefix.slot j).small m.R s.mem := ⟨atReg s (by decide) (by omega) gp,by change j < m.R;omega⟩
  have outside : Outside 64 ((NativeRopePrefix.slot j).eval s.mem) := by rw [p];exact .inr (by omega)
  unfold NativeRopePrefix.put
  rw [←p,←value];exact .store cap outside small

private theorem before (m : Model) (src dst n w p : ℕ) (s : NatState) (stable : Stable m) (fits : Fit m src dst n)
    (width : w ≤ n) (start : p < n) (st : NativeCatalogSortPass.Ready m src dst n w p s) :
    let L:=min w (n-p)
    let R:=min w (n-p-L)
    ∃ d,BEval m.R prepare s 5 d ∧ NativeCatalogSortPass.Ready m src dst n w p d ∧
      d.mem 60=src+p ∧ d.mem 62=src+p+L ∧ d.mem 61=src+p+L ∧ d.mem 63=src+p+L+R ∧ d.mem (m.g+12)=dst+p ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,128 ≤ j → j≠m.g+12 → d.mem j=s.mem j := by
  dsimp only
  obtain ⟨glo,gR,sl,dl,sR,dR,ab,sc,dc,srcCells,dstCells,fields,c62,c63⟩:=fits
  obtain ⟨valid,g,ss,dd,nn,ww,pp⟩:=st
  let L:=min w (n-p)
  let C:=min w (n-p-L)
  let a:=s.put 60 (src+p)
  let b:=a.put 62 (src+p+L)
  let c:=b.put 61 (src+p+L)
  let v:=c.put 63 (src+p+L+C)
  let d:=v.put (m.g+12) (dst+p)
  have aFrame (j : ℕ) (h : j≠60) : a.mem j=s.mem j := keep _ _ _ _ h
  have bFrame (j : ℕ) (h : j≠60) (h' : j≠62) : b.mem j=s.mem j := (keep _ _ _ _ h').trans (aFrame j h)
  have cFrame (j : ℕ) (h : j≠60) (h' : j≠62) (q : j≠61) : c.mem j=s.mem j := (keep _ _ _ _ q).trans (bFrame j h h')
  have vFrame (j : ℕ) (h : j≠60) (h' : j≠62) (q : j≠61) (r : j≠63) : v.mem j=s.mem j := (keep _ _ _ _ r).trans (cFrame j h h' q)
  have lg : L ≤ n-p := min_le_right ..
  have ls := loadSlot m 13 src s glo gR (by decide) g ss (by omega)
  have ps := loadSlot m 17 p s glo gR (by decide) g pp (by omega)
  have a0 : BEval m.R (.set 60 (NativeCatalogSortPass.source+offset)) s 1 a := setVal s ⟨ls.1,ps.1⟩ (by
    change (NativeRopePrefix.value 13).eval s.mem+(NativeRopePrefix.value 17).eval s.mem=src+p;exact congrArg₂ (·+·) ls.2 ps.2)
  have ag : a.mem 6=m.g := g
  have a60 : a.mem 60=src+p := by simp [a,NatState.put]
  have la := loadSlot m 15 n a glo gR (by decide) ag ((aFrame _ (by omega)).trans nn) (by omega)
  have wa := loadSlot m 16 w a glo gR (by decide) ag ((aFrame _ (by omega)).trans ww) (by omega)
  have pa := loadSlot m 17 p a glo gR (by decide) ag ((aFrame _ (by omega)).trans pp) (by omega)
  have a1 : BEval m.R (.set 62 (reg 60+leftLength)) a 1 b := setVal a
    ⟨atReg a (by decide) (by omega) a60,⟨wa.1,⟨la.1,pa.1⟩⟩⟩ (by
      change a.mem 60+min ((NativeRopePrefix.value 16).eval a.mem) ((NativeRopePrefix.value 15).eval a.mem-(NativeRopePrefix.value 17).eval a.mem)=src+p+L
      rw [a60,wa.2,la.2,pa.2])
  have b62 : b.mem 62=src+p+L := by simp [b,NatState.put]
  have a2 : BEval m.R (.set 61 (reg 62)) b 1 c := setVal b (atReg b (by decide) (by omega) b62) b62
  have cg : c.mem 6=m.g := g
  have c61 : c.mem 61=src+p+L := by simp [c,NatState.put]
  have sc := loadSlot m 13 src c glo gR (by decide) cg ((cFrame _ (by omega) (by omega) (by omega)).trans ss) (by omega)
  have nc := loadSlot m 15 n c glo gR (by decide) cg ((cFrame _ (by omega) (by omega) (by omega)).trans nn) (by omega)
  have wc := loadSlot m 16 w c glo gR (by decide) cg ((cFrame _ (by omega) (by omega) (by omega)).trans ww) (by omega)
  have rc := atReg c (by decide) (by omega : src+p+L < m.R) c61
  have a3 : BEval m.R (.set 63 (reg 61+rightLength)) c 1 v := setVal c ⟨rc,⟨wc.1,⟨⟨sc.1,nc.1⟩,rc⟩⟩⟩ (by
    change c.mem 61+min ((NativeRopePrefix.value 16).eval c.mem) ((NativeRopePrefix.value 13).eval c.mem+(NativeRopePrefix.value 15).eval c.mem-c.mem 61)=src+p+L+C
    rw [sc.2,nc.2,wc.2,c61]
    have h : src+n-(src+p+L)=n-p-L := by omega
    rw [h])
  have vg : v.mem 6=m.g := g
  have dv := loadSlot m 14 dst v glo gR (by decide) vg ((vFrame _ (by omega) (by omega) (by omega) (by omega)).trans dd) (by omega)
  have pv := loadSlot m 17 p v glo gR (by decide) vg ((vFrame _ (by omega) (by omega) (by omega) (by omega)).trans pp) (by omega)
  have a4 : BEval m.R (NativeRopePrefix.put 12 (target+offset)) v 1 d := saveSlot m 12 (dst+p) _ v glo gR (by decide) vg
    ⟨dv.1,pv.1⟩ (by change (NativeRopePrefix.value 14).eval v.mem+(NativeRopePrefix.value 17).eval v.mem=dst+p;rw [dv.2,pv.2])
  have dFrame (j : ℕ) (h : 128 ≤ j) (sep : j≠m.g+12) : d.mem j=s.mem j :=
    (keep _ _ _ _ sep).trans (vFrame j (by omega) (by omega) (by omega) (by omega))
  have av : m.valid a := stable s _ _ valid (.inl rfl)
  have bv : m.valid b := stable a _ _ av (.inr (.inr (.inr c62)))
  have cv : m.valid c := stable b _ _ bv (.inr (.inl rfl))
  have vv : m.valid v := stable c _ _ cv (.inr (.inr (.inr c63)))
  have dv' : m.valid d := stable v _ _ vv (.inr (.inr (.inl rfl)))
  refine ⟨d,.seq a0 (.seq a1 (.seq a2 (.seq a3 (.seq a4 (.skip _))))),?_,?_,?_,?_,?_,?_,rfl,rfl,dFrame⟩
  · exact ⟨dv', (keep _ _ _ _ (by omega)).trans vg,
      (dFrame _ (by omega) (by omega)).trans ss,(dFrame _ (by omega) (by omega)).trans dd,(dFrame _ (by omega) (by omega)).trans nn,
      (dFrame _ (by omega) (by omega)).trans ww,(dFrame _ (by omega) (by omega)).trans pp⟩
  · rw [keep v _ _ 60 (by omega),keep c _ _ 60 (by decide),keep b _ _ 60 (by decide),keep a _ _ 60 (by decide)];exact a60
  · rw [keep v _ _ 62 (by omega),keep c _ _ 62 (by decide),keep b _ _ 62 (by decide)];exact b62
  · rw [keep v _ _ 61 (by omega),keep c _ _ 61 (by decide)];exact c61
  · rw [keep v _ _ 63 (by omega)];simp [v,NatState.put,L,C]
  · simp [d,NatState.put]
private theorem leftVal (a b : List ℕ) (i : ℕ) (h : i < a.length) : (a++b)[i]! = a[i]! := by
  have hi : i < (a++b).length := by simp;omega
  rw [getElem!_pos (a++b) i hi,getElem!_pos a i h,List.getElem_append_left h]
private theorem rightVal (a b : List ℕ) (i : ℕ) (h : i < b.length) : (a++b)[a.length+i]! = b[i]! := by
  have hi : a.length+i < (a++b).length := by simp;omega
  rw [getElem!_pos (a++b) (a.length+i) hi,getElem!_pos b i h,List.getElem_append_right (by omega)]
  simp
private theorem arrays {m : ℕ→ℕ} {p a b} : wordsAt m p (a++b) ↔ wordsAt m p a ∧ wordsAt m (p+a.length) b := by
  constructor
  · intro h
    refine ⟨fun i hi=>?_,fun i hi=>?_⟩
    · have h' : i < (a++b).length := by simp;omega
      exact (h i h').trans (leftVal a b i hi)
    · have h' : a.length+i < (a++b).length := by simp;omega
      rw [Nat.add_assoc];exact (h _ h').trans (rightVal a b i hi)
  · rintro ⟨l,r⟩ i hi
    by_cases h : i < a.length
    · exact (l i h).trans (leftVal a b i h).symm
    · have j : i-a.length < b.length := by simp at hi;omega
      have eq : a.length+(i-a.length)=i := by omega
      rw [←eq,←Nat.add_assoc]
      exact (r _ j).trans (rightVal a b _ j).symm


private theorem splitChunks (w : ℕ) (xs : List ℕ) :
    xs=(xs.take w)++((xs.drop w).take w)++xs.drop (2*w) := by
  rw [List.append_assoc,show xs.drop (2*w)=(xs.drop w).drop w by rw [List.drop_drop,two_mul]]
  simp [List.take_append_drop]

private theorem passPerm (m : Model) (w : ℕ) (xs : List ℕ) : (paired m w xs).Perm xs := by
  by_cases live : 0 < w ∧ 0 < xs.length
  · have h := passPerm m w (xs.drop (2*w))
    rw [paired,dif_pos live]
    have e : (m.merge (xs.take w) ((xs.drop w).take w)).Perm ((xs.take w)++((xs.drop w).take w)) := List.merge_perm_append _
    exact (e.append h).trans (splitChunks w xs ▸ List.Perm.refl _)
  · rw [paired,dif_neg live]
termination_by xs.length
decreasing_by simp only [List.length_drop];omega

private theorem advancePos (m : Model) (src dst n w p : ℕ) (s : NatState) (stable : Stable m) (fit : Fit m src dst n)
    (width : w ≤ n) (start : p ≤ n) (st : NativeCatalogSortPass.Ready m src dst n w p s) :
    ∃ d,BEval m.R next s 1 d ∧ NativeCatalogSortPass.Ready m src dst n w (min n (p+2*w)) d ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀j,j≠m.g+17 → d.mem j=s.mem j := by
  obtain ⟨floor,space,_,_,sR,_,_,_,_,_,_,wfields,_,_⟩:=fit
  obtain ⟨ok,g,ss,dd,nn,ww,pp⟩:=st
  let d:=s.put (m.g+17) (min n (p+2*w))
  obtain ⟨ns,nv⟩:=loadSlot m 15 n s floor space (by decide) g nn (by omega)
  obtain ⟨ws,wv⟩:=loadSlot m 16 w s floor space (by decide) g ww (by omega)
  obtain ⟨ps,pv⟩:=loadSlot m 17 p s floor space (by decide) g pp (by omega)
  have trace : BEval m.R next s 1 d := saveSlot m 17 (min n (p+2*w)) _ s floor space (by decide) g
    ⟨ns,⟨ps,⟨by change 2 < m.R;omega,ws⟩⟩⟩ (by
      change min ((NativeRopePrefix.value 15).eval s.mem) ((NativeRopePrefix.value 17).eval s.mem+2*(NativeRopePrefix.value 16).eval s.mem)=_
      rw [nv,pv,wv])
  have df (j : ℕ) (h : j≠m.g+17) : d.mem j=s.mem j := keep _ _ _ _ h
  have field : control m (m.g+17) := by unfold NativeCatalogSortPass.control;omega
  have live : m.valid d := stable s _ _ ok (.inr (.inr (.inr (wfields _ field).2)))
  exact ⟨d,trace,⟨live,(df _ (by omega)).trans g,(df _ (by omega)).trans ss,(df _ (by omega)).trans dd,
    (df _ (by omega)).trans nn,(df _ (by omega)).trans ww,by simp [d,NatState.put]⟩,rfl,rfl,df⟩

private theorem preserve {p : ℕ} {a : List ℕ} {s d : NatState} (h : wordsAt s.mem p a)
    (f : ∀j,p ≤ j → j < p+a.length → d.mem j=s.mem j) : wordsAt d.mem p a := by
  intro i hi;exact (f _ (by omega) (by omega)).trans (h i hi)

private theorem cutoff (n w p : ℕ) (xs : List ℕ) (len : xs.length=n-p) (start : p < n) (wPos : 0 < w) :
    let A:=xs.take w
    let B:=(xs.drop w).take w
    let C:=xs.drop (2*w)
    let shift:=min n (p+2*w)
    A.length=min w (n-p) ∧ B.length=min w (n-p-min w (n-p)) ∧ p+A.length+B.length=shift ∧
      shift ≤ n ∧ p < shift ∧ C.length=n-shift ∧ count A B+C.length=xs.length := by
  simp only [List.length_take,List.length_drop,count]
  omega

private theorem executePass (m : Model) (src dst n w p : ℕ) (xs : List ℕ) (s : NatState) (stable : Stable m) (oracle : Oracle m)
    (layout : Fit m src dst n) (wPos : 0 < w) (width : w  ≤  n) (pIn : p  ≤  n) (len : xs.length=n-p)
    (ready : NativeCatalogSortPass.Ready m src dst n w p s) (arr : wordsAt s.mem (src+p) xs) (fits : ∀j∈xs,j < m.R) :
    ∃ (cost endPos : ℕ) (d : NatState),cost  ≤  1+(m.budget+15)*xs.length ∧ BEval m.R (loop m.compare) s cost d ∧
      n  ≤  endPos ∧ NativeCatalogSortPass.Ready m src dst n w endPos d ∧ wordsAt d.mem (dst+p) (paired m w xs) ∧
      d.input=s.input ∧ d.output=s.output ∧ NativeCatalogSortPass.Frame m (dst+p) xs.length s d := by
  have light := layout
  obtain ⟨floor,space,slo,dlo,srcFit,dstFit,apart,srcSep,dstSep,holdsS,holdsD,holdsWork,_,_⟩:=light
  have g : s.mem 6=m.g := ready.2.1
  have n0 : s.mem (m.g+15)=n := ready.2.2.2.2.1
  have p0 : s.mem (m.g+17)=p := ready.2.2.2.2.2.2
  obtain ⟨ps,pe⟩:=loadSlot m 17 p s floor space (by decide) g p0 (by omega)
  obtain ⟨ns,ne⟩:=loadSlot m 15 n s floor space (by decide) g n0 (by omega)
  by_cases live : p < n
  · let A:=xs.take w
    let B:=(xs.drop w).take w
    let C:=xs.drop (2*w)
    let shift:=min n (p+2*w)
    have ⟨aLen,bLen,block,cap,pos,remain,total⟩:=cutoff n w p xs len live wPos
    change A.length=min w (n-p) at aLen
    change B.length=min w (n-p-min w (n-p)) at bLen
    change p+A.length+B.length=shift at block
    change shift ≤ n at cap
    change p < shift at pos
    change C.length=n-shift at remain
    change count A B+C.length=xs.length at total
    have eShift : p+count A B=shift := by unfold count;omega
    have part : xs=A++B++C := splitChunks w xs
    have srcArray : wordsAt s.mem (src+p) (A++B++C) := part ▸ arr
    obtain ⟨ab,tail⟩:=arrays.mp srcArray
    obtain ⟨aa,bb⟩:=arrays.mp ab
    have c0 : wordsAt s.mem (src+shift) C := by
      rw [List.length_append,show src+p+(A.length+B.length)=src+shift by omega] at tail
      exact tail
    obtain ⟨u,prep,uReady,u60,u62,u61,u63,u12,ui,uo,uf⟩:=before m src dst n w p s stable layout width live ready
    rw [←aLen] at u62 u61
    rw [←bLen,←aLen] at u63
    have sNo (j : ℕ) (lo : src ≤ j) (hi : j < src+n) : j≠m.g+12 := by omega
    have dNo (j : ℕ) (lo : dst ≤ j) (hi : j < dst+n) : j≠m.g+12 := by omega
    have uA : wordsAt u.mem (src+p) A := preserve aa (fun j lo hi=>uf j (by omega) (sNo j (by omega) (by omega)))
    have uB : wordsAt u.mem (src+p+A.length) B := preserve bb (fun j lo hi=>uf j (by omega) (sNo j (by omega) (by omega)))
    have lB : ∀i∈A,i < m.R := fun i hi=>fits i (List.mem_of_mem_take hi)
    have rB : ∀i∈B,i < m.R := fun i hi=>fits i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
    have outS (j : ℕ) (lo : src ≤ j) (hi : j < src+n) : outside (dst+p) (count A B) j :=
      apart.elim (fun h=>.inl (by omega)) (fun h=>.inr (by omega))
    have fit : NativeMergeCatalog.Layout m (src+p) (src+p+A.length) (dst+p) A B :=
      ⟨floor,by omega,by omega,by omega,by omega,by omega,by omega,by omega,⟨lB,rB⟩,
        fun j lo hi=>⟨(holdsS j (by omega) (by omega)).1,sNo j (by omega) (by omega),outS j (by omega) (by omega)⟩,
        fun j lo hi=>⟨(holdsS j (by omega) (by omega)).1,sNo j (by omega) (by omega),outS j (by omega) (by omega)⟩,
        fun j lo hi=>⟨(holdsD j (by omega) (by omega)).1,dNo j (by omega) (by omega),(holdsD j (by omega) (by omega)).2⟩⟩
    have st : NativeMergeCatalog.Ready m (src+p) (src+p+A.length) (dst+p) A B u :=
      ⟨uReady.1,uReady.2.1,u60,u61,u62,u63,u12,uA,uB⟩
    obtain ⟨k,v,kt,run,final,out,vi,vo,vf⟩:=native_merge_sorted_catalog_references.1 m (src+p) (src+p+A.length) (dst+p) A B u stable oracle fit st
    have work (j : ℕ) (h12 : m.g+12 < j) (h18 : j < m.g+18) : v.mem j=u.mem j := by
      have out : outside (dst+p) (count A B) j := dstSep.elim (fun h=>.inr (by omega)) (fun h=>.inl (by omega))
      exact vf j (holdsWork j ⟨by omega,h18⟩).1 (by omega) (by omega) out
    have vReady : NativeCatalogSortPass.Ready m src dst n w p v := by
      obtain ⟨_,_,u13,u14,u15,u16,u17⟩:=uReady
      exact ⟨final.1,final.2.1,(work _ (by omega) (by omega)).trans u13,(work _ (by omega) (by omega)).trans u14,
        (work _ (by omega) (by omega)).trans u15,(work _ (by omega) (by omega)).trans u16,(work _ (by omega) (by omega)).trans u17⟩
    obtain ⟨b,advance,bReady,bi,bo,bf⟩:=advancePos m src dst n w p v stable layout width pIn vReady
    have blockRun : BEval m.R (NativeCatalogSortPass.step m.compare) s (5+(k+1)) b := .seq prep (.seq run advance)
    have bC : wordsAt b.mem (src+shift) C := preserve c0 (fun j lo hi=>by
      have inside : src ≤ j ∧ j < src+n := by omega
      have fact := sNo j inside.1 inside.2
      exact (bf _ (by omega)).trans ((vf j (holdsS j inside.1 inside.2).1 (by omega) fact (outS j inside.1 inside.2)).trans (uf _ (by omega) fact)))
    have outLen : (m.merge A B).length=count A B := by simp [Model.merge,count]
    have bOut : wordsAt b.mem (dst+p) (m.merge A B) := preserve out (fun j lo hi=>by
      have inside : j < dst+n := by omega
      exact bf j (by omega))
    obtain ⟨j,endPos,d,jt,loopRun,last,lastReady,endData,di,doo,df⟩:=executePass m src dst n w shift C b stable oracle layout wPos width cap remain bReady bC
      (fun a ha=>fits a (List.mem_of_mem_drop ha))
    have ms : 0 < count A B := by omega
    have mult : 8  ≤  8*count A B := by omega
    have time : 1+(5+(k+1))+j  ≤  1+(m.budget+15)*xs.length := by
      calc
        _ ≤ 8+(m.budget+7)*count A B+j := by omega
        _ ≤ (m.budget+15)*count A B+j := by
          have split : (m.budget+15)*count A B=(m.budget+7)*count A B+8*count A B := by
            rw [show m.budget+15=(m.budget+7)+8 by omega,Nat.add_mul (m.budget+7) 8]
          rw [split];omega
        _ ≤ (m.budget+15)*count A B+(1+(m.budget+15)*C.length) := Nat.add_le_add_left jt _
        _ = _ := by rw [←total,Nat.mul_add];omega
    have original (i : ℕ) (held : m.held i) (lo : 128 ≤ i) (control : ¬NativeCatalogSortPass.control m i)
        (separate : outside (dst+p) xs.length i) : d.mem i=s.mem i := by
      have not12 : i≠m.g+12 := fun eq=>control (eq ▸ ⟨by omega,by omega⟩)
      have not17 : i≠m.g+17 := fun eq=>control (eq ▸ ⟨by omega,by omega⟩)
      have one : outside (dst+p) (count A B) i := separate.elim Or.inl (fun h=>.inr (by omega))
      have later : outside (dst+shift) C.length i := separate.elim (fun h=>.inl (by omega)) (fun h=>.inr (by omega))
      exact (df _ held lo control later).trans ((bf _ not17).trans ((vf _ held lo not12 one).trans (uf _ lo not12)))
    have mdata : wordsAt d.mem (dst+p) (m.merge A B++paired m w C) := by
      apply arrays.mpr
      refine ⟨preserve bOut (fun i lo hi=>?_),?_⟩
      · have dBound : dst ≤ i ∧ i < dst+n := by omega
        have control : ¬NativeCatalogSortPass.control m i := by intro h;obtain ⟨a,b⟩:=h;omega
        exact df i (holdsD i dBound.1 dBound.2).1 (by omega) control (.inl (by omega))
      · rw [outLen,show dst+p+count A B=dst+shift by omega]
        exact endData
    have nonempty : 0 < xs.length := by omega
    have math : paired m w xs=m.merge A B++paired m w C := by rw [paired,dif_pos ⟨wPos,nonempty⟩]
    rw [←math] at mdata
    exact ⟨1+(5+(k+1))+j,endPos,d,time,.more ⟨ps,ns⟩ (by change (NativeRopePrefix.value 17).eval s.mem < (NativeRopePrefix.value 15).eval s.mem;rw [pe,ne];exact live) blockRun loopRun,
      last,lastReady,mdata,di.trans (bi.trans (vi.trans ui)),doo.trans (bo.trans (vo.trans uo)),original⟩
  · have eq : n=p := by omega
    have empty : xs=[] := List.length_eq_zero_iff.mp (by omega : xs.length=0)
    subst xs
    have tr : BEval m.R (loop m.compare) s 1 s := .stop ⟨ps,ns⟩ (by change (NativeRopePrefix.value 15).eval s.mem ≤ (NativeRopePrefix.value 17).eval s.mem;rw [pe,ne];omega)
    exact ⟨1,p,s,by simp,tr,by omega,ready,by simp [paired,wordsAt],rfl,rfl,fun _ _ _ _ _=>rfl⟩
termination_by xs.length
decreasing_by have z := remain;omega

theorem solution : NativeCatalogSortPass.Spec := by
  refine ⟨executePass,?_,passPerm⟩
  intro cmp room
  have mergeRoom := native_merge_sorted_catalog_references.2 cmp room
  dsimp only [NativeCatalogSortPass.pass,NativeCatalogSortPass.loop,NativeCatalogSortPass.step,NativeCatalogSortPass.prepare,NativeCatalogSortPass.next,NativeCatalogSortPass.source,target,offset,lengthInput,widthInput,leftLength,rightLength,restLength,
    NativeRopePrefix.put,NativeRopePrefix.slot,NativeRopePrefix.value,cmds,List.foldr_nil,List.foldr_cons,Cmd.room,Expr.need,HSub.hSub,Sub.sub]
  repeat' first | exact mergeRoom | apply And.intro | exact True.intro | decide
