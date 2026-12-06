-- Prove2me | solution 1 for ssc_d1_combined_factor_words
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:53.145937+00:00
-- url     : https://prove2.me/submissions/48e7bfd9-ef33-4dd5-afa3-9c28bf81f793

import Definitions.hex_1e.hex_12.Def_SscSplitSearch
import Theorems.hex_a4.hex_df.Thm_ssc_d1_carryless_factor_test

open Ssc Ssc.D1 Ssc.D1.SplitSearch

private theorem allWords (n : ℕ) (w : Fin n→Bool) : w∈RingCode.bitWords n := by
  induction n with
  | zero =>
    have eq : w=Fin.elim0 := funext (fun i=>Fin.elim0 i)
    simp [eq,RingCode.bitWords]
  | succ n ih =>
    cases eq : w 0
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨Fin.tail w,ih _,eq ▸ Fin.cons_self_tail w⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨Fin.tail w,ih _,eq ▸ Fin.cons_self_tail w⟩)

private theorem asWord (x : List Bool) (n : ℕ) (len : x.length=n) : ∃w : Fin n→Bool,List.ofFn w=x := by
  subst n; exact ⟨fun j=>x[j.val],by simp⟩

private theorem takePart (i : ℕ) (x : List Bool) (h : i≤x.length) : WordChunk.padded i x=x.take i := by
  have a := WordChunk.readPrefix (x.take i) (x.drop i)
  rwa [List.take_append_drop,List.length_take_of_le h] at a

/-- One word encodes both monic factors: each proper split of that word is tried. -/
theorem solution {n} (w : Fin n→Bool) :
    ((RingCode.bitWords n).any (fun c=>existsSplit (List.ofFn c) (List.ofFn w)))=hasWordFactor w := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨c,_,ok⟩ := List.any_eq_true.mp h
    obtain ⟨i,positive,limit,hit⟩ := (witness (List.ofFn c) (List.ofFn w) 0 ((List.ofFn c).length-1)).mp ok
    simp only [Nat.zero_add,List.length_ofFn] at limit
    let k := i-1
    have eq : k+1=i := by dsimp [k]; omega
    have small : k<n-1 := by omega
    have cap : i≤(List.ofFn c).length := by simp; omega
    obtain ⟨v,vl⟩ := asWord ((List.ofFn c).take i) (k+1) (by rw [List.length_take_of_le cap,eq])
    obtain ⟨u,ul⟩ := asWord ((List.ofFn c).drop i) (n-(k+1)) (by simp [eq])
    have mat := ssc_d1_carryless_factor_test (by omega : k+1+(n-(k+1))=n) v u w
    rw [vl,ul] at mat
    unfold cut at hit
    rw [takePart _ _ cap,mat] at hit
    exact List.any_eq_true.mpr ⟨k,List.mem_range.mpr small,List.any_eq_true.mpr ⟨v,allWords _ _,
      List.any_eq_true.mpr ⟨u,allWords _ _,hit⟩⟩⟩
  · intro h
    obtain ⟨k,small,ok⟩ := List.any_eq_true.mp h
    obtain ⟨v,_,ok⟩ := List.any_eq_true.mp ok
    obtain ⟨u,_,hit⟩ := List.any_eq_true.mp ok
    have small := List.mem_range.mp small
    let x := List.ofFn v++List.ofFn u
    have len : x.length=n := by simp [x]; omega
    obtain ⟨c,re⟩ := asWord x n len
    refine List.any_eq_true.mpr ⟨c,allWords _ _,?_⟩
    rw [re]; apply (witness x (List.ofFn w) 0 (x.length-1)).mpr
    refine ⟨k+1,by omega,by omega,?_⟩
    have left : WordChunk.padded (k+1) x=List.ofFn v := by simpa only [List.length_ofFn] using WordChunk.readPrefix (List.ofFn v) (List.ofFn u)
    have right : x.drop (k+1)=List.ofFn u := by simpa only [List.length_ofFn] using List.drop_append_length (l₁:=List.ofFn v) (l₂:=List.ofFn u)
    rw [cut,left,right,ssc_d1_carryless_factor_test (by omega : k+1+(n-(k+1))=n)]
    exact hit
