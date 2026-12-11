-- Prove2me | solution 1 for DynApproxIdx.Main.native_interned_query_letters_model
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:52:55.837932+00:00
-- url     : https://prove2.me/submissions/1ee7a157-e275-43ec-a37e-618609695b2c

import Definitions.hex_b9.hex_16.Def_DynApproxIdx_Main_NativeQueryLetterModels
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeQueryLetterModels DynApproxIdx.Main.NumericParsePass
open DynApproxIdx.Main.OrderedNameTable DynApproxIdx.Main.MeasuredSequence
open DynApproxIdx.Main.NativeQueryLetterDescriptors (items)

private def schema (L : List ParseSymbol) : ParseSymbol → Key
  | .letter c => Key.letter c
  | .power c n => Key.power (L.idxOf c) n
  | .pair c d => Key.pair (L.idxOf c) (L.idxOf d)
private theorem key_inj {L : List ParseSymbol} (u : L.Nodup) (k l : Key) (x : ParseSymbol)
    (a : decode L k=some x) (b : decode L l=some x) : k=l := by
  have inv (k : Key) (a : decode L k=some x) :
      k=schema L x := by
    have name (i : ℕ) (c : ParseSymbol) (e : L[i]?=some c) : L.idxOf c=i := by
      obtain ⟨hi,v⟩ := List.getElem?_eq_some_iff.mp e
      rw [←v];exact u.idxOf_getElem _ hi
    cases k with
    | letter z => cases a;rfl
    | power i n =>
      cases v : L[i]? with
      | none => simp [decode,v] at a
      | some c => simp [decode,v] at a;subst x;simp [schema,name i c v]
    | pair i j =>
      cases v : L[i]? <;> cases w : L[j]? <;> simp [decode,v,w] at a
      subst x;simp [schema,name _ _ v,name _ _ w]
  exact (inv k a).trans (inv l b).symm
private theorem retained {L L' : List ParseSymbol} (prefixes : L <+: L') (i : ℕ) (x : ParseSymbol) (v : L[i]?=some x) :
    L'[i]?=some x := by
  obtain ⟨tail,rfl⟩ := prefixes
  exact (List.getElem?_append_left (List.getElem?_eq_some_iff.mp v).choose).trans v
private theorem decode_ext {L L' : List ParseSymbol} (pre : L <+: L') (k : Key) (x : ParseSymbol) (v : decode L k=some x) :
    decode L' k=some x := by
  cases k with
  | letter a => exact v
  | power i n =>
    cases a : L[i]? with
    | none => simp [decode,a] at v
    | some c => simpa [decode,retained pre i c a] using (show some (.power c n : ParseSymbol)=some x by simpa [decode,a] using v)
  | pair i j =>
    cases a : L[i]? <;> cases b : L[j]? <;> simp [decode,a,b] at v
    simpa [decode,retained pre _ _ a,retained pre _ _ b] using v
private theorem intern_ok (t : Table) (L : List ParseSymbol) (m : models t L) (k : Key) (x : ParseSymbol) (v : decode L k=some x) :
    let z := intern t k
    ∃ L', L <+: L' ∧ models z.2 L' ∧ L'[z.1]?=some x ∧ L'.length ≤ L.length+1 := by
  intro z
  obtain ⟨table,nodup,len,rows⟩ := m
  obtain ⟨out,hit,mem,preserve,cost,_⟩ := ordered_signature_name_interning t k table
  by_cases existed : ∃ n,(k,n)∈flatten t
  · obtain ⟨n,h⟩ := existed
    obtain ⟨e,same⟩ := preserve n h
    obtain ⟨s,a,b⟩ := rows _ h
    change decode L k=some s at b
    have sx : s=x := Option.some.inj (b.symm.trans v)
    exact ⟨L,by rfl,by rw [same];exact ⟨table,nodup,len,rows⟩,by rw [e,←sx];exact a,by omega⟩
  · have unused : x∉L := by
      intro hx
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hx
      have mi : i∈Names t := table.2.2.mem_iff.mpr (List.mem_range.mpr (by omega))
      obtain ⟨e,he,id⟩ := List.mem_map.mp mi
      obtain ⟨y,ey,dy⟩ := rows e he
      have yy : y=x := by rw [id,List.getElem?_eq_getElem hi] at ey;exact (Option.some.inj ey).symm.trans eq
      subst y;have kk := key_inj nodup e.1 k x dy v
      exact existed ⟨i,by simpa [←id,←kk] using he⟩
    have newID : z.1=count t := by
      change (intern t k).1=_
      cases eq : (lookup k t).found with
      | none => simp [intern,eq]
      | some n =>
        have old : (intern t k).2=t := by simp [intern,eq]
        rw [old] at hit;exact False.elim (existed ⟨_,hit⟩)
    let L' := L++[x]
    have pre : L <+: L' := ⟨[x],rfl⟩
    have named : L'[z.1]?=some x := by simp [L',newID,←len]
    have size : count z.2=L.length+1 := by
      have h : z.1∈Names z.2 := List.mem_map.mpr ⟨_,hit,rfl⟩
      have ub := List.mem_range.mp (out.2.2.mem_iff.mp h);change count z.2 ≤ count t+1 at cost;change z.1 < count z.2 at ub;omega
    refine ⟨L',pre,⟨out,by simp [L',List.nodup_append,nodup];intro y hy eq;exact unused (eq ▸ hy),by simp [L',size],?_⟩,named,by simp [L']⟩
    intro e he
    rcases (mem e).mp he with old|rfl
    · obtain ⟨y,a,b⟩ := rows e old;exact ⟨y,retained pre _ _ a,decode_ext pre _ _ b⟩
    · exact ⟨x,named,decode_ext pre _ _ v⟩
theorem solution : NativeQueryLetterModels.Spec := by
  intro t L P model
  induction P generalizing t L with
  | nil => exact ⟨L,by rfl,model,.nil,le_rfl⟩
  | cons x P ih =>
    let z:=intern t (.letter x)
    obtain ⟨L₁,pre₁,model₁,named,len₁⟩:=intern_ok t L model (.letter x) (.letter x) rfl
    obtain ⟨L₂,pre₂,model₂,spelled,len₂⟩:=ih z.2 L₁ model₁
    exact ⟨L₂,pre₁.trans pre₂,model₂,.cons (retained pre₂ _ _ named) spelled,
      by simp only [List.length_cons];omega⟩
