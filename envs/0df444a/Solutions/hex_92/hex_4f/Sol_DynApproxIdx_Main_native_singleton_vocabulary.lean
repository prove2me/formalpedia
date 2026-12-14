-- Prove2me | solution 1 for DynApproxIdx.Main.native_singleton_vocabulary
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:53:00.865575+00:00
-- url     : https://prove2.me/submissions/35416b28-e754-44a9-8d4d-5c1a4fccdadb

import Definitions.hex_5e.hex_7a.Def_DynApproxIdx_Main_NativeSingletonVocabulary
import Theorems.hex_f2.hex_14.Thm_DynApproxIdx_Main_ordered_signature_name_interning

open DynApproxIdx.Main NativeSingletonVocabulary
open OrderedNameTable MeasuredSequence NumericParsePass NativeFaithfulExtend

private theorem token_spell (a i : ℕ) : (token a i).spell = [a] := by
  induction i with
  | zero => rfl
  | succ i ih => simp [token, ParseSymbol.spell,ih]

private theorem token_inj (a : ℕ) : Function.Injective (token a) := by
  intro i j
  induction i generalizing j with
  | zero => cases j <;> simp [token]
  | succ i ih =>
    cases j with
    | zero => simp [token]
    | succ j => simp [token]; exact fun e => ih e

private theorem key_inj (a : ℕ) : Function.Injective (key a) := by
  intro i j
  cases i <;> cases j <;> simp [key]

private theorem vocab_lookup (a n i : ℕ) (h : i < n) :
    (vocabulary a n)[i]? = some (token a i) := by
  rw [List.getElem?_eq_getElem (by simp [vocabulary,h])]
  simp [vocabulary]

private theorem vocab_nodup (a n : ℕ) : (vocabulary a n).Nodup :=
  List.nodup_range.map (token_inj a)

private theorem canonical (a n i : ℕ) (h : i < n) :
    (vocabulary a n)[i]? = some (token a i) ∧
    vocDec (vocabulary a n) i = token a i ∧
    vocName (vocabulary a n) (token a i) = i ∧ (token a i).spell = [a] := by
  have e := vocab_lookup a n i h
  refine ⟨e, by simp [vocDec,e], ?_, token_spell a i⟩
  obtain ⟨lt, v⟩ := List.getElem?_eq_some_iff.mp e
  rw [←v]
  exact (vocab_nodup a n).idxOf_getElem _ lt

private theorem next (a n : ℕ) (ok : valid (dictionary a n)) (size : count (dictionary a n) = n)
    (ent : ∀ e, e ∈ flatten (dictionary a n) ↔ ∃ i < n, e = (key a i,i)) :
    (intern (dictionary a n) (key a n)).1 = n := by
  have h := (ordered_signature_name_interning _ (key a n) ok).2.1
  cases eq : (lookup (key a n) (dictionary a n)).found with
  | none => simp [intern,eq,size]
  | some i =>
    have same : (intern (dictionary a n) (key a n)).2 = dictionary a n := by simp [intern,eq]
    rw [same] at h
    obtain ⟨j,lt,v⟩ := (ent _).mp h
    have := key_inj a (congrArg Prod.fst v)
    omega

private theorem exact_dictionary (a n : ℕ) :
    valid (dictionary a n) ∧ count (dictionary a n) = n ∧
    (∀ e, e ∈ flatten (dictionary a n) ↔ ∃ i < n, e = (key a i,i)) := by
  induction n with
  | zero =>
    exact ⟨⟨(by intro t h; cases h), List.Pairwise.nil, List.Perm.refl []⟩, rfl,
      by simp [dictionary,flatten]⟩
  | succ n ih =>
    obtain ⟨ok,size,ent⟩ := ih
    have id := next a n ok size ent
    obtain ⟨valid',hit,mem,_,le,_⟩ := ordered_signature_name_interning _ (key a n) ok
    have ub := List.mem_range.mp (valid'.2.2.mem_iff.mp
      (show (intern (dictionary a n) (key a n)).1 ∈ Names (dictionary a (n+1)) from
        List.mem_map.mpr ⟨_,hit,rfl⟩))
    unfold dictionary
    refine ⟨valid', by omega, ?_⟩
    intro e
    rw [mem e,id,ent]
    constructor
    · rintro (⟨i,lt,rfl⟩|rfl)
      · exact ⟨i,by omega,rfl⟩
      · exact ⟨n,by omega,rfl⟩
    · rintro ⟨i,lt,rfl⟩
      by_cases eq : i = n
      · right; rw [eq]
      · exact Or.inl ⟨i,by omega,rfl⟩

private theorem dictionary_model (a n : ℕ) :
    models (dictionary a n) (vocabulary a n) := by
  obtain ⟨ok,size,ent⟩ := exact_dictionary a n
  refine ⟨ok,vocab_nodup a n,by simp [vocabulary,size],?_⟩
  intro e h
  obtain ⟨i,lt,rfl⟩ := (ent e).mp h
  refine ⟨_,vocab_lookup a n i lt,?_⟩
  cases i with
  | zero => rfl
  | succ i => simp [NumericParsePass.decode,key,token,vocab_lookup a n i (by omega)]

private theorem operation_label (left : ℕ → Finset ParseSymbol) (a j : ℕ) :
    (operation left j).apply [token a (label j)] = [token a (label (j+1))] := by
  unfold operation
  split
  · rw [show label (j+1) = label j+1 by unfold label;omega]
    rfl
  · rw [show label (j+1) = label j by unfold label;omega]
    rfl

theorem solution : NativeSingletonVocabulary.Spec := by
  refine ⟨?_,canonical,?_⟩
  · intro a n
    obtain ⟨ok,size,ent⟩ := exact_dictionary a n
    exact ⟨dictionary_model a n,size,next a n ok size ent,ent⟩
  intro left a n j h op x dec name
  obtain ⟨_,hd,hn,hs⟩ := canonical a n _ h
  refine ⟨?_,?_,?_,?_,operation_label left a j⟩
  · intro t ht
    change some _ = some t at ht
    cases ht
    exact Good.leaf _
  · intro e he
    simp [x,row,leaf,flatten,tip,Tree.contents] at he
    subst e
    cases side left a j <;> trivial
  · intro t ht
    change some _ = some t at ht
    cases ht
    simp only [leaf,tip,MeasuredSpliceCompanion.entry,SignatureArena.encode]
    by_cases h0 : j%2 = 0
    · simp [side,operation,h0,op,PreparedParseContexts.faithful,dec,name,hd,hn,hs,
        MeasuredSpliceCompanion.decode,NativeOrderedLookup.parts,NativeParseInfo.flag]
    · by_cases hm : token a (label j) ∈ left (j/2) <;>
        simp [side,operation,h0,hm,op,PreparedParseContexts.faithful,dec,name,hd,hn,hs,
          MeasuredSpliceCompanion.decode,NativeOrderedLookup.parts,NativeParseInfo.flag]
  · simp [PreparedParseContexts.symbols,x,row,leaf,tip,MeasuredSpliceCompanion.entry,
      SignatureArena.encode,NativeContextRead.word,dec,hd]

