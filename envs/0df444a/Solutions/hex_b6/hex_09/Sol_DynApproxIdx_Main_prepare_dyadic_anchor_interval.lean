-- Prove2me | solution 1 for DynApproxIdx.Main.prepare_dyadic_anchor_interval
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T19:47:14.127198+00:00
-- url     : https://prove2.me/submissions/61a4545e-3ec0-4b58-90b5-0628cfbc1d76

import Definitions.hex_f4.hex_74.Def_DynApproxIdx_Main_DyadicAnchorPreparation
import Theorems.hex_14.hex_ac.Thm_DynApproxIdx_Main_delayed_dyadic_schedule
import Theorems.hex_99.hex_a6.Thm_DynApproxIdx_Main_repack_frozen_anchor_blocks

open DynApproxIdx.Main DynApproxIdx.Main.DyadicAnchorPreparation DynApproxIdx.Main.FrozenAnchorBlocks
open DynApproxIdx.Main.FrozenAnchorCompaction DynApproxIdx.Main.LocatedAnchorCatalog

private theorem full_cover (n : ℕ) : (cover n).flatMap births=List.range n ∧ (cover n).length ≤ 3*(Nat.log 2 n+1)+2 := by
  obtain ⟨decomp,len,rlen,_⟩:=(delayed_dyadic_schedule n).1
  constructor
  · change ((DelayedDyadic.blocks n).map _++(DelayedDyadic.recent n).map _).flatMap births=_
    rw [List.flatMap_append,List.flatMap_map,List.flatMap_map]
    have past : (DelayedDyadic.blocks n).flatMap (fun b=>births (Piece.completed b.1 b.2))=(DelayedDyadic.blocks n).flatMap DelayedDyadic.entries := rfl
    have last : (DelayedDyadic.recent n).flatMap (fun i=>births (Piece.individual i))=DelayedDyadic.recent n := by simp [births,size,start]
    rw [past,last,decomp]
  · simp only [cover,List.length_append,List.length_map];omega

private theorem limits (p : Piece) (q : ℕ) (member : q∈births p) : start p ≤ q ∧ q <  start p+size p := by
  obtain ⟨i,hi,eq⟩:=List.mem_range'.mp member
  simp at eq;omega

private theorem same_window (h j : ℕ) (p : Piece) (inside : p∈cover ((j+1)*2^h)) (q : ℕ) (member : q∈births p) :
    j*2^h ≤ q ↔ j*2^h ≤  start p := by
  obtain ⟨lo,hi⟩:=limits p q member
  constructor
  · intro known
    cases p with
    | individual i=>simpa [births,start,size,List.range'] using (show j*2^h ≤ i by simp [start,size] at lo hi;omega)
    | completed e i=>
      let B:=2^h
      let W:=2^e
      have wp : 0 < W := pow_pos (by decide) _
      have block : (e,i)∈DelayedDyadic.blocks ((j+1)*2^h) := by
        simpa [cover] using inside
      have ready:=(delayed_dyadic_schedule ((j+1)*2^h)).1.2.2.2 (e,i) block
      change (i+3)*W ≤ (j+1)*B at ready
      change i*W ≤ q at lo
      change q < i*W+W at hi
      change j*B ≤ q at known
      change j*B ≤ i*W
      by_cases pos : e ≤ h
      · have factor : B=2^(h-e)*W := by
          change 2^h=2^(h-e)*2^e
          rw [←pow_add,Nat.sub_add_cancel pos]
        rw [factor,←Nat.mul_assoc] at known ⊢
        have rank : j*2^(h-e) ≤ i := by
          by_contra! less
          have bound:=Nat.mul_le_mul_right W (show i+1 ≤ j*2^(h-e) by omega)
          rw [Nat.add_mul,one_mul] at bound;omega
        exact Nat.mul_le_mul_right W rank
      · have upper : B ≤ W := Nat.pow_le_pow_right (by decide) (by omega : h ≤ e)
        simp only [Nat.add_mul,one_mul] at ready
        omega
  · intro h;omega

private theorem select_by_birth (ps : List Piece) (cut : ℕ)
    (consistent : ∀ p∈ps,∀ q∈births p,cut ≤ q ↔ cut ≤  start p) :
    (ps.filter (fun p=>decide (cut ≤  start p))).flatMap births=(ps.flatMap births).filter (fun i=>decide (cut ≤ i)) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    have comp:=consistent p (by simp)
    have next:=ih (fun t m=>consistent t (List.mem_cons_of_mem _ m))
    change ((p::ps).filter _).flatMap births=(births p++ps.flatMap births).filter _
    simp only [List.filter_cons,List.filter_append,decide_eq_true_eq]
    by_cases keep : cut ≤  start p
    · have good : (births p).filter (fun i=>decide (cut ≤ i))=births p :=
        List.filter_eq_self.mpr (fun x mem=>decide_eq_true ((comp x mem).mpr keep))
      rw [if_pos keep,good,List.flatMap_cons,next]
    · have bad : (births p).filter (fun i=>decide (cut ≤ i))=[] :=
        List.filter_eq_nil_iff.mpr (fun x mem h=>keep ((comp x mem).mp (of_decide_eq_true h)))
      rw [if_neg keep,bad,List.nil_append,next]

private theorem window_exact (h j : ℕ) : (window h j).flatMap births=List.range' (j*2^h) (2^h) := by
  let n:=(j+1)*2^h
  let a:=j*2^h
  let B:=2^h
  have whole : n=a+B := by simp [n,a,B,Nat.add_mul]
  change ((cover n).filter _).flatMap births=_
  rw [select_by_birth (cover n) a (same_window h j),(full_cover n).1]
  have split : List.range n=List.range a++List.range' a B := by
    simpa [List.range_eq_range',whole] using (List.range'_append_1 (s:=0) (m:=a) (n:=B)).symm
  have clear : (List.range a).filter (fun i=>decide (a ≤ i))=[] :=
    List.filter_eq_nil_iff.mpr (fun x mem hh=>by have:=List.mem_range.mp mem;have:=of_decide_eq_true hh;omega)
  have keep : (List.range' a B).filter (fun i=>decide (a ≤ i))=List.range' a B :=
    List.filter_eq_self.mpr (fun x mem=>by obtain ⟨k,_,eq⟩:=List.mem_range'.mp mem;apply decide_eq_true;simp at eq;omega)
  rw [split,List.filter_append,clear,keep,List.nil_append]

private theorem budget (ps : List Piece) (source : Piece→Block) (per : ℕ)
    (cap : ∀ p∈ps,(source p).table.size ≤ per*size p) :
    FrozenAnchorCompaction.mass (ps.map source) ≤ per*(ps.flatMap births).length := by
  induction ps with
  | nil=>simp [FrozenAnchorCompaction.mass]
  | cons p ps ih=>
    have hp:=cap p (by simp)
    have next:=ih (fun t mem=>cap t (List.mem_cons_of_mem _ mem))
    have len : (births p).length=size p := by simp [births]
    change (source p).table.size+FrozenAnchorCompaction.mass (ps.map source) ≤ _
    rw [List.flatMap_cons,List.length_append,Nat.mul_add,len];omega

private theorem combine (ps : List Piece) (source : Piece→Block) (texts : ℕ→List ℕ) (batch : ℕ→List Located)
    (words : ∀ p∈ps,(view texts (source p)).Perm ((births p).flatMap batch)) :
    (pool texts (ps.map source)).Perm ((ps.flatMap births).flatMap batch) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>
    rw [List.flatMap_cons,List.flatMap_append]
    exact (words p (by simp)).append (ih (fun q mem=>words q (List.mem_cons_of_mem _ mem)))

theorem solution (h j per : ℕ) (source : Piece→Block) (texts : ℕ→List ℕ) (batch : ℕ→List Located)
    (r : ∀ p∈cover ((j+1)*2^h), Ready (source p) ∧ (source p).table.size ≤ per*size p ∧
      (view texts (source p)).Perm ((births p).flatMap batch)) :
    let n:=(j+1)*2^h
    let src:=window h j
    let built:=build source h j
    let cap:=per*2^h
    src.flatMap births=List.range' (j*2^h) (2^h) ∧
    src.length ≤ 3*(Nat.log 2 n+1)+2 ∧
    FrozenAnchorCompaction.mass (src.map source) ≤ cap ∧
    Ready built.1 ∧ built.1.table.size ≤ cap ∧
    (view texts built.1).Perm ((List.range' (j*2^h) (2^h)).flatMap batch) ∧
    built.2 ≤ cap*(2*Nat.clog 2 (cap+1)+3*(Nat.log 2 n+1)+7) := by
  intro n src built cap
  have subset : ∀ p∈src,p∈cover n := fun p hp=>(List.mem_filter.mp hp).1
  have count:= (List.length_filter_le (fun p=>decide (j*2^h ≤  start p)) (cover n)).trans (full_cover n).2
  change src.length ≤ _ at count
  have exactRange:=window_exact h j
  change src.flatMap births=_ at exactRange
  have limit:=budget src source per (fun p hp=>(r p (subset p hp)).2.1)
  rw [exactRange,List.length_range'] at limit
  have ok : ∀ b∈src.map source,Ready b := by
    intro b mem;obtain ⟨p,hp,rfl⟩:=List.mem_map.mp mem;exact (r p (subset p hp)).1
  have spec:=repack_frozen_anchor_blocks (src.map source) ok
  have output:=(spec.2.2.2.2.2 texts).1
  have joins:=combine src source texts batch (fun p hp=>(r p (subset p hp)).2.2)
  rw [exactRange] at joins
  refine ⟨exactRange,count,limit,spec.1,spec.2.2.2.1.trans limit,output.trans joins,?_⟩
  refine spec.2.2.2.2.1.trans (Nat.mul_le_mul limit ?_)
  have w : Nat.clog 2 (FrozenAnchorCompaction.mass (src.map source)+1) ≤ Nat.clog 2 (cap+1) := Nat.clog_mono_right 2 (Nat.add_le_add_right limit 1)
  rw [List.length_map];omega
