-- Prove2me | solution 1 for DynBrooks.reclaim_packed_page
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T15:51:14.101353+00:00
-- url     : https://prove2.me/submissions/05c6aaf4-6e67-40b3-9333-b38e3b2b47de

import Definitions.hex_75.hex_85.Def_DynBrooks_PackedPageReclamation

open DynBrooks DynApproxIdx.Main

private theorem pn_at {pages : List ℕ} {i k : ℕ} (nd : pages.Nodup) (h : pages[i]?=some k) :
    pageNumber pages k=i+1 := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp h
  have hm := List.mem_of_getElem? h
  simpa [pageNumber,hm,← eq] using nd.idxOf_getElem i hi

private theorem eq_index {pages : List ℕ} {i j : ℕ} (nd : pages.Nodup) (hi : i<pages.length)
    (hj : j<pages.length) (h : pages[i]?=pages[j]?) : i=j := by
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at h
  exact nd.getElem_inj_iff.mp (Option.some.inj h)

private theorem pn_inj {pages : List ℕ} {i j : ℕ} (h : 0<pageNumber pages i)
    (same : pageNumber pages i=pageNumber pages j) : i=j := by
  by_cases hi : i∈pages
  · by_cases hj : j∈pages
    · have eq : pages.idxOf i=pages.idxOf j := by simpa [pageNumber,hi,hj] using same
      exact Option.some.inj ((List.getElem?_idxOf hi).symm.trans ((congrArg (fun n : ℕ => pages[n]?) eq).trans (List.getElem?_idxOf hj)))
    · simp [pageNumber,hi,hj] at same
  · simp [pageNumber,hi] at h

private theorem order (pages : List ℕ) (r retired moved : ℕ) (nd : pages.Nodup)
    (rq : pages[r]?=some retired) (mq : pages[pages.length-1]?=some moved) :
    let rest := compactPageOrder pages r moved
    rest.Nodup ∧ rest.toFinset=pages.toFinset.erase retired ∧
    ∀ k, pageNumber rest k = if k=retired then 0 else if k=moved then r+1 else pageNumber pages k := by
  let p := pages.length-1
  let rest := compactPageOrder pages r moved
  let g (j : ℕ) := if j=r then p else j
  have hr := (List.getElem?_eq_some_iff.mp rq).1
  have hp : p<pages.length := (List.getElem?_eq_some_iff.mp mq).1
  have len : rest.length=p := by simp [rest,compactPageOrder,p]
  have glt (j : ℕ) (hj : j<p) : g j<pages.length := by dsimp [g]; split <;> omega
  have gne (j : ℕ) (hj : j<p) : g j≠r := by dsimp [g]; split <;> omega
  have readAt (j : ℕ) (hj : j<p) : rest[j]?=pages[g j]? := by
    change (pages.dropLast.set r moved)[j]?=_
    rw [List.getElem?_set]
    by_cases h : j=r
    · subst j
      rw [if_pos rfl,if_pos (by simpa [p] using hj)]
      simpa [g,p] using mq.symm
    · rw [if_neg (Ne.symm h),List.getElem?_dropLast,if_pos hj]
      simp [g,h]
  have nd' : rest.Nodup := by
    apply List.nodup_iff_getElem?_ne_getElem?.mpr
    intro i j hij hj he
    rw [len] at hj
    rw [readAt i (by omega),readAt j hj] at he
    have eq := eq_index nd (glt i (by omega)) (glt j hj) he
    dsimp [g] at eq
    split at eq <;> split at eq <;> omega
  have member (k : ℕ) : k∈rest ↔ k∈pages ∧ k≠retired := by
    constructor
    · intro hm
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
      have jlt : j<p := len ▸ (List.getElem?_eq_some_iff.mp hj).1
      rw [readAt j jlt] at hj
      refine ⟨List.mem_of_getElem? hj,?_⟩
      rintro rfl
      exact gne j jlt (eq_index nd (glt j jlt) hr (hj.trans rq.symm))
    · rintro ⟨hm,hk⟩
      let i := pages.idxOf k
      have ilt : i<pages.length := List.idxOf_lt_length_of_mem hm
      have get : pages[i]?=some k := List.getElem?_idxOf hm
      have ir : i≠r := by rintro rfl; exact hk (Option.some.inj (get.symm.trans rq))
      apply List.mem_iff_getElem?.mpr
      by_cases last : i=p
      · have rb : r<p := by dsimp [p] at *; omega
        exact ⟨r,by rw [readAt r rb]; simpa [g,last] using get⟩
      · have ib : i<p := by dsimp [p] at *; omega
        exact ⟨i,by rw [readAt i ib]; simpa [g,ir] using get⟩
  change rest.Nodup ∧ rest.toFinset=pages.toFinset.erase retired ∧ ∀ k, pageNumber rest k = _
  refine ⟨nd',?_,?_⟩
  · ext k
    simp [member,and_comm]
  · intro k
    by_cases killed : k=retired
    · subst k
      have hm : retired ∉ rest := by simp [member]
      simp [pageNumber,hm]
    · rw [if_neg killed]
      by_cases movedKey : k=moved
      · subst k
        have rb : r<p := by
          by_contra hlo
          have eq : r=p := by dsimp [p] at *; omega
          apply killed
          rw [eq] at rq
          exact Option.some.inj (mq.symm.trans rq)
        have h : rest[r]?=some moved := by rw [readAt r rb]; simpa [g] using mq
        simpa using pn_at nd' h
      · rw [if_neg movedKey]
        by_cases present : k∈pages
        · let i := pages.idxOf k
          have ilt : i<pages.length := List.idxOf_lt_length_of_mem present
          have get : pages[i]?=some k := List.getElem?_idxOf present
          have ir : i≠r := by rintro rfl; exact killed (Option.some.inj (get.symm.trans rq))
          have ip : i≠p := by intro e; rw [e] at get; exact movedKey (Option.some.inj (get.symm.trans mq))
          have ib : i<p := by dsimp [p] at *; omega
          have h : rest[i]?=some k := by rw [readAt i ib]; simpa [g,ir] using get
          exact (pn_at nd' h).trans (pn_at nd get).symm
        · have hm : k∉rest := fun h => present ((member k).mp h).1
          simp [pageNumber,hm,present]

private theorem row_disjoint {base stride m i j : ℕ} (hm : m ≤ stride) (hij : i<j) :
    packedPageField base stride i 0 + 2*m ≤ packedPageField base stride j 0 := by
  have h := Nat.mul_le_mul_left stride (show i+1≤j by omega)
  unfold packedPageField
  nlinarith only [h,hm]

private theorem at_row {base stride m i j f : ℕ} (hm : m ≤ stride) (hf : f < m) :
    inPage (packedPageField base stride i f) (packedPageField base stride j 0) m ↔ i=j := by
  have eq : packedPageField base stride i f=packedPageField base stride i 0+2*f := by simp [packedPageField]
  rw [eq]
  constructor
  · intro ⟨_,lo,hi⟩
    rcases lt_trichotomy i j with h|h|h
    · have h' := row_disjoint (base:=base) hm h
      omega
    · exact h
    · have h' := row_disjoint (base:=base) hm h
      omega
  · rintro rfl
    unfold inPage
    refine ⟨by simp [packedPageField,Nat.add_mod],by omega,by omega⟩

private theorem slot_odd (k : ℕ) : directorySlot k %2=1 := by
  apply Nat.mod_two_eq_one_iff_testBit_zero.mpr
  simp [directorySlot]

private theorem field_addr {w} {base stride row bank key : ℕ} {mem : ℕ → BitVec w}
    (ptr : (mem (directorySlot key)).toNat = 2*stride*row) :
    payloadAddress mem base bank key = packedPageField base stride row (4*bank+key%2) := by
  rw [payloadAddress,ptr,payloadLane,packedPageField]
  ring

private theorem rowNumberBound (pages : List ℕ) (k : ℕ) : pageNumber pages k≤pages.length := by
  by_cases hm : k∈pages
  · simpa [pageNumber,hm] using List.idxOf_lt_length_of_mem hm
  · simp [pageNumber,hm]

private theorem bounded_field {base stride f n row cap : ℕ} (hn : row≤n) (hf : f < stride)
    (hcap : 2*(base+stride*(n+1))<cap) : packedPageField base stride row f<cap := by
  have m := Nat.mul_le_mul_left stride hn
  unfold packedPageField
  nlinarith only [m,hf,hcap]

theorem solution (hmove : RelocatePageSpec) : PackedPageReclamationSpec := by
  refine ⟨order,?_⟩
  intro P entry m link w base banks stride r retired moved ω c cells pages
  dsimp only
  intro hbase hstride hlanes hm hcap nd atR atL retiredOdd movedOdd pc rs rd two zero rowL rowR disp
    view pointers emptyBucket sentinel
  let n := pages.length
  let src := packedPageField base stride n 0
  let dst := packedPageField base stride (r+1) 0
  let rest := compactPageOrder pages r moved
  let d := run P ω c (5*m+2)
  have hr : r<n := (List.getElem?_eq_some_iff.mp atR).1
  have hn : 0<n := by omega
  have sameOrDisjoint : src=dst ∨ src+2*m ≤ dst ∨ dst+2*m ≤ src := by
    by_cases h : r+1=n
    · left; simp [src,dst,h]
    · exact Or.inr (Or.inr (row_disjoint hm (by omega)))
  have capFields (i : ℕ) (hi : i < m) :
      src+2*i<2^w ∧ dst+2*i<2^w := by
    have a := bounded_field (base:=base) (show n≤n from le_rfl) (show i < stride by omega) hcap
    have b := bounded_field (base:=base) (show r+1≤n by omega) (show i < stride by omega) hcap
    simpa [src,dst,packedPageField] using And.intro a b
  have fieldsLo (row : ℕ) : 32 ≤ packedPageField base stride row 0 := by unfold packedPageField; omega
  obtain ⟨endpc,_,_,frame,cost⟩ := hmove P entry m link w ω c src dst moved retired pc rs rd two zero
    rowL rowR movedOdd retiredOdd (by have := fieldsLo n; dsimp [src]; omega)
    (by have := fieldsLo (r+1); dsimp [dst]; omega) (by simp [src,packedPageField])
    (by simp [dst,packedPageField]) sameOrDisjoint capFields
  have newnum := (order pages r retired moved nd atR atL).2.2
  have newP (k : ℕ) : (d.mem (directorySlot k)).toNat=2*stride*pageNumber rest (directorySlot k) := by
    have odd := slot_odd k
    have hp : ¬inPage (directorySlot k) src m := fun q => by have := q.1; omega
    have hq : ¬inPage (directorySlot k) dst m := fun q => by have := q.1; omega
    change ((run P ω c (5*m+2)).mem (directorySlot k)).toNat=_
    rw [frame _ (by omega) (by omega) (by omega)]
    change (relocatedRead c.mem src dst m moved retired (c.mem 14) (directorySlot k)).toNat=2*stride*pageNumber (compactPageOrder pages r moved) _
    rw [newnum]
    by_cases rk : directorySlot k=retired
    · simp [relocatedRead,rk]
    · by_cases mk : directorySlot k=moved
      · have limit : 2*stride*(r+1)<2^w := by
          have a := bounded_field (base:=base) (show r+1≤n by omega) (show 0 < stride from hstride) hcap
          unfold packedPageField at a
          nlinarith only [a]
        simp only [relocatedRead,if_neg rk,if_pos mk,disp,BitVec.toNat_ofNat,Nat.mod_eq_of_lt limit]
      · simp [relocatedRead,rk,mk,hp,hq,pointers]
  have physical (row f : ℕ) (hf : f < m) :
      d.mem (packedPageField base stride row f) =
        if row=n then 0 else if row=r+1 then c.mem (packedPageField base stride n f)
        else c.mem (packedPageField base stride row f) := by
    let a := packedPageField base stride row f
    have even : a%2=0 := by simp [a,packedPageField,Nat.add_mod]
    have lo : 32≤a := by dsimp [a,packedPageField]; omega
    change (run P ω c (5*m+2)).mem a=_
    rw [frame _ (by omega) (by omega) (by omega)]
    rw [relocatedRead,if_neg (by omega : a≠retired),if_neg (by omega : a≠moved)]
    have sr : inPage a src m ↔ row=n := at_row hm hf
    have dr : inPage a dst m ↔ row=r+1 := at_row hm hf
    simp only [sr,dr]
    by_cases sl : row=n
    · simp [sl]
    · simp only [if_neg sl]
      split
      · rename_i h
        subst row
        congr 1
        simp [a,src,dst,packedPageField]
      · rfl
  refine ⟨endpc,?_,newP,physical,cost⟩
  intro b hb k hk
  let key := directorySlot k
  let f := 4*b+k%2
  have par : k%2<2 := Nat.mod_lt _ (by decide)
  have field : f < m := by dsimp [f]; omega
  have rnum : pageNumber pages retired=r+1 := pn_at nd atR
  have mnum : pageNumber pages moved=n := by
    have h := pn_at nd atL
    dsimp [n] at hn ⊢
    omega
  have oldValue : c.mem (packedPageField base stride (pageNumber pages key) f)=cells (b,k) := by
    rw [← field_addr (bank:=b) (pointers k)]
    exact (view b hb k hk).2
  have addr := field_addr (base:=base) (bank:=b) (newP k)
  change payloadAddress d.mem base b k < 2^w ∧ d.mem (payloadAddress d.mem base b k)=cells (b,k)
  rw [addr]
  change packedPageField base stride (pageNumber rest key) f<2^w ∧ d.mem (packedPageField base stride (pageNumber rest key) f)=_
  have hlen : rest.length=n-1 := by simp [rest,compactPageOrder,n]
  refine ⟨bounded_field (rowNumberBound rest key |>.trans (by omega)) (by omega) hcap,?_⟩
  rw [physical _ _ field]
  change (if pageNumber (compactPageOrder pages r moved) key=n then 0 else
    if pageNumber (compactPageOrder pages r moved) key=r+1 then c.mem (packedPageField base stride n f)
    else c.mem (packedPageField base stride (pageNumber (compactPageOrder pages r moved) key) f))=_
  rw [newnum key]
  by_cases kill : key=retired
  · rw [if_pos kill,if_neg (by omega : 0≠n),if_neg (by omega : 0≠r+1),emptyBucket b hb k kill]
    have addr0 : packedPageField base stride 0 f=payloadLane base b+2*(k%2) := by
      dsimp [packedPageField,payloadLane,f]; ring
    rw [addr0]
    exact sentinel b hb _ par
  · rw [if_neg kill]
    by_cases mv : key=moved
    · rw [if_pos mv]
      have different : r+1≠n := by
        intro eq
        have ix : r=pages.length-1 := by dsimp [n] at *; omega
        rw [ix] at atR
        exact kill (mv.trans (Option.some.inj (atL.symm.trans atR)))
      simp only [if_neg different]
      rwa [mv,mnum] at oldValue
    · rw [if_neg mv]
      have noL : pageNumber pages key≠n := by
        intro eq
        exact mv (pn_inj (by omega) (eq.trans mnum.symm))
      have noR : pageNumber pages key≠r+1 := by
        intro eq
        exact kill (pn_inj (by omega) (eq.trans rnum.symm))
      simpa only [if_neg noL,if_neg noR] using oldValue
