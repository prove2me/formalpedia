-- Prove2me | solution 1 for FixedMachinePrec.restricted_rank_separator_marks
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:25:36.865661+00:00
-- url     : https://prove2.me/submissions/62aa3123-6769-4146-92db-7740534a77b9

import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator
import Theorems.hex_82.hex_12.Thm_FixedMachinePrec_common_cutoff_spare_endpoint

open FixedMachinePrec



private theorem full_count {N m} {p : Fin N → Fin N → Prop} {W S} (hs : IsFullSchedule p m W S) : W.card = m*S.length := by
  obtain ⟨hslot,hdis,hu,horder⟩ := hs
  clear horder
  rw [← hu]; clear hu
  induction S with
  | nil => simp
  | cons a s ih =>
    have hd := List.pairwise_cons.mp hdis
    have dj : Disjoint a (s.foldr (· ∪ ·) ∅) := by
      have aux (l : List (Finset (Fin N))) (h : ∀ b ∈ l, Disjoint a b) : Disjoint a (l.foldr (· ∪ ·) ∅) := by
        induction l with
        | nil => simp
        | cons b l ih => simp [h b (by simp),ih (fun c hc => h c (by simp [hc]))]
      exact aux _ hd.1
    simp only [List.foldr_cons,Finset.card_union_of_disjoint dj,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [(hslot a (by simp)).1,ih (fun b hb => hslot b (by simp [hb])) hd.2,Nat.add_comm]

private theorem normalized_exists {N} (p : Fin N → Fin N → Prop) (m : ℕ) (U : Finset (Fin N)) (pri : List (Fin N))
    (hm : 3 ≤ m) (hf : ∃ S, IsFullSchedule p m U S) : ∃ S, IsNormalized p m U pri S := by
  classical
  let enum := ((Finset.range (U.card+1)).biUnion fun n => (Finset.univ : Finset (Fin n → Finset (Fin N))).image List.ofFn).filter (IsFullSchedule p m U)
  have mem (S) (hs : IsFullSchedule p m U S) : S ∈ enum := by
    have h := full_count hs
    have hlen : S.length < U.card+1 := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨S.length,Finset.mem_range.mpr hlen,Finset.mem_image.mpr ⟨S.get,Finset.mem_univ _,by simp⟩⟩,hs⟩
  obtain ⟨S,hs⟩ := hf
  obtain ⟨Z,hZ,hmin⟩ := Finset.exists_min_image enum (priEnc pri) ⟨S,mem S hs⟩
  exact ⟨Z,(Finset.mem_filter.mp hZ).2,fun T hT => hmin T (mem T hT)⟩


private theorem ranked_list {N} (p : Fin N → Fin N → Prop) (rank : Fin N → ℕ) (hr : IsTopoRank p rank) :
    ∃ pri : List (Fin N), pri.Nodup ∧ (∀ x, x ∈ pri) ∧ pri.Pairwise (fun x y => rank x < rank y) := by
  let f (x : Fin N) : Fin N := ⟨rank x - 1,by have := hr.1 x;omega⟩
  have inj : Function.Injective f := by
    intro x y e;apply hr.2.1;have h := congrArg Fin.val e; change rank x - 1 = rank y - 1 at h;have := hr.1 x;have := hr.1 y;omega
  let e := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
  let pri := List.ofFn e.symm
  have hd : pri.Nodup := List.nodup_ofFn_ofInjective e.symm.injective
  have mem (x : Fin N) : x ∈ pri := List.mem_ofFn.mpr ⟨e x,e.symm_apply_apply x⟩
  have index (x : Fin N) : pri.idxOf x = rank x-1 := by
    have hi : (e x).val < pri.length := by simpa [pri] using (e x).isLt
    have he : pri[(e x).val] = x := by simp [pri]
    have eq := hd.idxOf_getElem _ hi
    rw [he] at eq;exact eq
  refine ⟨pri,hd,mem,?_⟩
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj ij
  have ei := index pri[i]; have ej := index pri[j]
  rw [hd.idxOf_getElem i hi] at ei; rw [hd.idxOf_getElem j hj] at ej
  have := hr.1 pri[i];have := hr.1 pri[j];omega


private theorem prefix_threshold {N} (rank : Fin N → ℕ) (hr : ∀ x, 1 ≤ rank x ∧ rank x ≤ N)
    (A B : List (Fin N)) (sort : A.Pairwise (fun x y => rank x < rank y)) (k : ℕ) (hk : k ≤ A.length) :
    ∃ h ≤ N, priorityPrefix (A++B) k = A.toFinset.filter (fun x => rank x ≤ h) := by
  rw [priorityPrefix,List.take_append_of_le_length hk]
  cases k with
  | zero => refine ⟨0,by omega,?_⟩;ext x;simp;have := hr x;omega
  | succ k =>
    have ik : k<A.length := by omega
    refine ⟨rank A[k],(hr _).2,?_⟩
    ext x; simp only [List.mem_toFinset,Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      have hjk : j < k+1 := by simpa [List.length_take,Nat.min_eq_left hk] using hj
      have ja := hjk.trans_le hk
      simp only [List.getElem_take]
      refine ⟨List.getElem_mem ja,?_⟩
      by_cases e : j=k
      · simp [e]
      · exact (List.pairwise_iff_getElem.mp sort j k ja ik (by omega)).le
    · rintro ⟨hx,hle⟩;obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      have h : j<k+1 := by by_contra! hn;exact hle.not_gt (List.pairwise_iff_getElem.mp sort k j ik hj (by omega))
      have jl : j<(A.take (k+1)).length := by simp [List.length_take,Nat.min_eq_left hk,h]
      simpa only [List.getElem_take] using List.getElem_mem jl

set_option maxHeartbeats 1600000 in
theorem solution {N : ℕ} (m : ℕ) (hm : 3 ≤ m) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p)
    (rank : Fin N → ℕ) (hr : IsTopoRank p rank) (E I : Finset (Fin N)) (ideal : IsIdealIn p E I)
    (hf : ∃ S, IsFullSchedule p m E S) :
    ∃ (pri : List (Fin N)) (S : List (Finset (Fin N))) (marks : List ℕ) (last : ℕ),
      (∃ A B, pri=A++B ∧ A.toFinset=I ∧ B.toFinset=E \ I ∧ A.Pairwise (fun x y => rank x < rank y) ∧ B.Pairwise (fun x y => rank x < rank y)) ∧
      IsPriorityList p E pri ∧ IsNormalized p m E pri S ∧
      let sep := fun L r => if r=0 then L = ∅ else Separates p S L r
      (0::marks).Pairwise (· < ·) ∧ (0::marks).getLast? = some last ∧ sep I last ∧
      (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length ∧ ∃ k ≤ N, Separates p S (I.filter fun x => rank x ≤ k) t) ∧
      (0::marks).IsChain (fun r t => ∃ k ≤ N, let L := I.filter fun x => rank x ≤ k
        sep L r ∧ sep L t ∧ ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ E \ L, ¬p y e) := by
  classical
  obtain ⟨L,hd,hmem,ranked⟩ := ranked_list p rank hr
  have sorted : L.Pairwise (fun x y => ¬p y x) := ranked.imp (fun h hrev => h.asymm (hr.2.2 _ _ hrev))
  let A := L.filter fun x => decide (x ∈ I)
  let B := L.filter fun x => decide (x ∈ E \ I)
  have setA : A.toFinset = I := by ext x; simp [A,hmem]
  have setB : B.toFinset = E \ I := by ext x; simp [B,hmem]
  have disj (x) (hx : x ∈ A) (hy : x ∈ B) : False := (Finset.mem_sdiff.mp (setB ▸ List.mem_toFinset.mpr hy)).2 (setA ▸ List.mem_toFinset.mpr hx)
  have hdA : A.Nodup := hd.filter _
  have hdB : B.Nodup := hd.filter _
  have hall : (A ++ B).toFinset = E := by rw [List.toFinset_append,setA,setB]; ext x; simp; have := @ideal.1 x;tauto
  have hab : (A++B).Pairwise (fun x y => ¬p y x) := by
    refine List.pairwise_append.mpr ⟨sorted.filter _,sorted.filter _,?_⟩
    intro x hx y hy h
    have hiy := Finset.mem_sdiff.mp (setB ▸ List.mem_toFinset.mpr hy)
    exact hiy.2 (ideal.2 x (setA ▸ List.mem_toFinset.mpr hx) y hiy.1 h)
  have hprior : IsPriorityList p E (A++B) := by
    refine ⟨List.nodup_append.mpr ⟨hdA,hdB,by grind⟩,hall,?_⟩
    intro x hx y hy hxy
    let P := A++B
    have hx' : x ∈ P := List.mem_toFinset.mp (hall ▸ hx)
    have hy' : y ∈ P := List.mem_toFinset.mp (hall ▸ hy)
    have ix := List.idxOf_lt_length_of_mem hx'
    have iy := List.idxOf_lt_length_of_mem hy'
    change P.idxOf x < P.idxOf y
    by_contra! rev
    rcases rev.eq_or_lt with e | e
    · have h : x = y := by
        have ex := List.getElem_idxOf ix
        simp only [← e] at ex
        exact ex.symm.trans (List.getElem_idxOf iy)
      exact hp.1 y (h ▸ hxy)
    · have h := List.pairwise_iff_getElem.mp hab _ _ iy ix e
      change ¬p P[P.idxOf x] P[P.idxOf y] at h
      rw [List.getElem_idxOf,List.getElem_idxOf] at h
      exact h hxy
  let pri := A++B
  obtain ⟨S,norm⟩ := normalized_exists p m E pri hm hf
  let pref := priorityPrefix pri
  let low (h : ℕ) := I.filter (fun x => rank x ≤ h)
  let sep := fun L r => if r=0 then L=∅ else Separates p S L r
  let edge (r t : ℕ) := ∃ k ≤ N, sep (low k) r ∧ sep (low k) t ∧ ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ E \ low k, ¬p y e
  let Good (l : List ℕ) := (0::l).Pairwise (· < ·) ∧ (0::l).IsChain edge ∧ ∀ t ∈ l, 1 ≤ t ∧ t ≤ S.length ∧ ∃ k ≤ N, Separates p S (low k) t
  have walk (k) (hk : k ≤ A.length) : ∃ l a, Good l ∧ (0::l).getLast? = some a ∧ sep (pref k) a := by
    induction k with
    | zero => exact ⟨[],0,⟨by simp,by simp,by simp⟩,rfl,by simp [sep,pref,priorityPrefix]⟩
    | succ k ih =>
      obtain ⟨l,a,good,last,prev⟩ := ih (by omega)
      have old : k < E.card := by
        have e := List.toFinset_card_of_nodup hdA;rw [setA] at e
        have := Finset.card_le_card ideal.1;omega
      have prev' : (if a=0 then pref k ⊆ (∅ : Finset (Fin N)) else Separates p S (pref k) a) := by simpa [sep] using prev
      obtain ⟨t,at',st,st',free⟩ := common_cutoff_spare_endpoint m p hp E pri hprior S norm k a old ∅ (by simp) prev'
      change (if t=0 then pref k ⊆ ∅ else Separates p S (pref k) t) at st
      change (if t=0 then pref (k+1) ⊆ ∅ else Separates p S (pref (k+1)) t) at st'
      have newSep : sep (pref (k+1)) t := by simpa [sep] using st'
      rcases at'.eq_or_lt with rfl|lt
      · exact ⟨l,a,good,last,newSep⟩
      · have nz : t≠0 := by omega
        rw [if_neg nz] at st
        obtain ⟨h,hN,eq⟩ := prefix_threshold rank hr.1 A B (ranked.filter _) k (by omega)
        change pref k = A.toFinset.filter _ at eq
        rw [setA] at eq
        change pref k = low h at eq
        have link : edge a t := ⟨h,hN,eq ▸ prev,by simpa [sep,nz,← eq] using st,eq ▸ free lt⟩
        have bound (x) (hx : x ∈ 0::l) : x ≤ a := by
          let L' := 0::l
          obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
          have e : L'[L'.length-1] = a := by simpa [L',List.getLast?_eq_getElem?] using last
          change L'[i] ≤ a;rw [← e]
          by_cases same : i=L'.length-1
          · simp [same]
          · exact (List.pairwise_iff_getElem.mp good.1 i (L'.length-1) hi (by simp [L']) (by change i < (0::l).length-1;change i ≠ (0::l).length-1 at same;omega)).le
        refine ⟨l++[t],t,⟨List.pairwise_append.mpr ⟨good.1,by simp,?_⟩,good.2.1.append (by simp) (by simpa [last] using link),?_⟩,by exact List.getLast?_append_cons (0::l) t [],newSep⟩
        · intro x hx y hy;obtain rfl := List.mem_singleton.mp hy;exact (bound x hx).trans_lt lt
        · intro x hx;rcases List.mem_append.mp hx with mem|mem
          · exact good.2.2 _ mem
          · obtain rfl := List.mem_singleton.mp mem
            exact ⟨st.2.1,st.2.2.1,h,hN,eq ▸ st⟩
  obtain ⟨l,a,g,last,sepL⟩ := walk A.length le_rfl
  have full : pref A.length = I := by simp [pref,pri,priorityPrefix,List.take_left,setA]
  exact ⟨pri,S,l,a,⟨A,B,rfl,setA,setB,ranked.filter _,ranked.filter _⟩,hprior,norm,g.1,last,full ▸ sepL,g.2.2,g.2.1⟩
