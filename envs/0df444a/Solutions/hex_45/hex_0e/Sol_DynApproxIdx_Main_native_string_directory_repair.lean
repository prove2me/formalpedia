-- Prove2me | solution 1 for DynApproxIdx.Main.native_string_directory_repair
-- status  : ACCEPTED   (prove)
-- author  : @pcharalampo
-- created : 2026-12-18T11:04:12.912975+00:00
-- url     : https://prove2.me/submissions/01fc59f7-58b0-4809-b823-5e34a96affc3

import Definitions.hex_55.hex_3c.Def_DynApproxIdx_Main_NativeStringRepair

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers
open NativeLiteralSliceEqual
open NativeFragmentEndpoint (depth)
open NativeContextRead (treeAt base)
open SignatureArena (Bin)
open StaticErrataOracleIndex (Corpus wordAt)

end DynApproxIdx.Main.StringDrivers
namespace DynApproxIdx.Main.StringDrivers
open SignatureArena (Bin)
variable {F G R H q d j n tag B : ℕ} {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol}
  {m m' f : ℕ → ℕ} {ops : List FragmentPass} {xs : List ParseSymbol}

theorem Placed.weaken {C p : ℕ} {t : Bin} (h : Placed G C m p t) (le : F ≤ G) : Placed F C m p t := by
  induction t generalizing p with
  | tip =>
    rw [Placed] at h ⊢
    exact ⟨le.trans h.1,le.trans h.2.1,trivial⟩
  | fork _ a b ia ib =>
    rw [Placed] at h ⊢
    exact ⟨le.trans h.1,le.trans h.2.1,ia h.2.2.1,ib h.2.2.2⟩

theorem Shelf.lower {tag xs} (s : Shelf G R H q tag name inv m d xs ops) (le : F ≤ G) :
    Shelf F R H q tag name inv m d xs ops := by
  induction s with
  | last l t => exact .last (le.trans l) t
  | step lo pl row small _ ih =>
    exact .step (le.trans lo) (fun u hu => (pl u hu).weaken le) row small ih

theorem Payload.lower {e a} (h : Payload G R H q B ops name inv m e a) (le : F ≤ G) :
    Payload F R H q B ops name inv m e a :=
  ⟨h.size,le.trans h.start,h.stop,h.data,h.root,h.top,h.column.lower le⟩

end DynApproxIdx.Main.StringDrivers

set_option autoImplicit false
namespace DynApproxIdx.Main.StringDrivers.Repair
/-
  Reuse the local append law from the checked semantic-context proof.
  This law is declaration-private in the original proof, so the dependency
  is reproduced, with the same hypotheses, in this namespace.
-/
open DynApproxIdx.Main DynApproxIdx.Main.NativeContextRead
open NativeParseInfo SignatureArena
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
abbrev W := List ParseSymbol
def Faith (name : ParseSymbol → ℕ) (xs : W) :=
  ∀ u ∈ xs, ∀ v ∈ xs, name u = name v → u = v
def Comb := ∀ (op : FragmentPass) (name : ParseSymbol → ℕ) (a b : W),
  a ≠ [] → b ≠ [] → Faith name (a++b) →
  combine (kind op) (numeric op name a) (numeric op name b) = numeric op name (a++b)

private theorem headRun (x : ParseSymbol) (xs : W) :
    ∃ n ys, parseRuns (x::xs) = (x,n)::ys := by
  rw [parseRuns]
  split
  · exact ⟨1,[],rfl⟩
  · split <;> exact ⟨_,_,rfl⟩

private theorem adj (op : FragmentPass) (x y : ParseSymbol) (xs : W) :
    (op.apply (x::y::xs)).length =
      fragmentChildStep op (some x) y + (op.apply (y::xs)).length := by
  cases op with
  | runs =>
    obtain ⟨n,ys,e⟩ := headRun y xs
    simp only [FragmentPass.apply,runLevel,List.length_map,parseRuns.eq_2 x _,e,fragmentChildStep]
    split <;> simp <;> omega
  | half L =>
    simp only [FragmentPass.apply,halfLevel.eq_3 L x y xs,fragmentChildStep]
    split
    · rename_i h
      cases xs with
      | nil => simp [halfLevel]
      | cons z zs => simp [halfLevel.eq_3 L y z zs,h.2]
    · simp [Nat.add_comm]

private theorem parents (op : FragmentPass) (x y : ParseSymbol) (a b : W) :
    (op.apply (x::a ++ y::b)).length =
      (op.apply (x::a)).length + (op.apply (y::b)).length -
        (1-fragmentChildStep op (x::a).getLast? y) := by
  induction a generalizing x with
  | nil =>
    rw [List.cons_append,List.nil_append,adj]
    cases op <;> simp [FragmentPass.apply,runLevel,parseRuns,halfLevel,fragmentChildStep] <;> split <;> omega
  | cons z zs ih =>
    rw [List.cons_append,List.cons_append,adj,adj op x z zs]
    have e := ih z
    rw [List.cons_append] at e
    rw [List.getLast?_cons_cons]
    have pos : 0 < (op.apply (y::b)).length := by
      cases op with
      | runs => obtain ⟨n,l,h⟩ := headRun y b; simp [FragmentPass.apply,runLevel,h]
      | half L => cases b <;> simp [FragmentPass.apply,halfLevel] <;> split <;> simp
    omega
open DynApproxIdx.Main.MeasuredParseEndpoints (runPrefix)
private theorem leading (a b : W) (ha : a ≠ []) (hb : b ≠ []) :
    runPrefix (a++b) =
      if runPrefix a=a.length ∧ a.head?=b.head? then a.length+runPrefix b else runPrefix a := by
  have h : (a++b).head? = a.head? := by cases a <;> simp_all
  unfold runPrefix
  rw [h,List.takeWhile_append]
  split
  · rename_i e
    by_cases he : a.head? = b.head?
    · rw [if_pos ⟨e,he⟩,List.length_append,he]
    · cases b with
      | nil => contradiction
      | cons y ys =>
        have g : some y ≠ a.head? := Ne.symm he
        simp [List.takeWhile,g,e,Ne.symm g]
  · rename_i e; simp [e]
theorem numeric_append : Comb := by
  intro op name a b ha hb hf
  have lead := leading a b ha hb
  have trail := leading b.reverse a.reverse (by simpa) (by simpa)
  rw [List.head?_reverse,List.head?_reverse,List.length_reverse] at trail
  have eh : (a++b).head? = a.head? := by cases a <;> simp_all
  have el : (a++b).getLast? = b.getLast? := by
    rw [List.getLast?_append,List.getLast?_eq_getLast hb];rfl
  have ep : (op.apply (a++b)).length = (op.apply a).length + (op.apply b).length -
      (1-fragmentChildStep op a.getLast? (b.head hb)) := by
    cases a <;> cases b <;> try contradiction
    exact parents op _ _ _ _
  have eq (x y : ParseSymbol) (hx : x ∈ a++b) (hy : y ∈ a++b) :
      name x = name y ↔ x=y := ⟨hf x hx y hy,congrArg name⟩
  have ef := eq (a.head ha) (b.head hb) (by simp [List.head_mem]) (by simp [List.head_mem])
  have et := eq (b.getLast hb) (a.getLast ha) (by simp [List.getLast_mem]) (by simp [List.getLast_mem])
  have ex := eq (a.getLast ha) (b.head hb) (by simp [List.getLast_mem]) (by simp [List.head_mem])
  have er : rebate (kind op) (numeric op name a) (numeric op name b) =
      1-fragmentChildStep op a.getLast? (b.head hb) := by
    cases op <;> simp [rebate,kind,numeric,NativeParseInfo.encode,MeasuredParseEndpoints.info,
      List.getLast?_eq_getLast ha,List.head?_eq_head hb,fragmentChildStep,flag,ex] <;>
      split_ifs <;> simp_all
  unfold combine
  rw [er]
  simp only [numeric,NativeParseInfo.encode,MeasuredParseEndpoints.info,eh,el,ep,List.reverse_append,lead,trail,
    List.length_append,fragmentSpelling,List.flatMap_append,List.head?_eq_head ha,List.head?_eq_head hb,
    List.getLast?_eq_getLast ha,List.getLast?_eq_getLast hb]
  simp [ef,et]

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeCompanionReplay NativeNumericFormation
open NativeContextRead (treeAt)
open RangeTree.RAM

theorem parts_unique {k k' : OrderedNameTable.Key}
    (e : NativeOrderedLookup.parts k = NativeOrderedLookup.parts k') : k=k' := by
  cases k <;> cases k' <;> simp_all [NativeOrderedLookup.parts]

variable {R B p top : ℕ} {m : ℕ → ℕ} {x y : Bin}

/-- The raw object at an address uniquely determines every field of the
logical tree. In particular the witness in Healthy cannot be a different
representation of the object named by the returned root. -/
theorem placed_unique (a : placed B R top m p x) (b : placed B R top m p y) : x=y := by
  induction x generalizing y p with
  | tip k n =>
    rw [placed] at a
    cases y with
    | tip k' n' =>
      rw [placed] at b
      have h (i : Fin 13) := (a.2.2.1 i).symm.trans (b.2.2.1 i)
      have en : n=n' := h ⟨1,by decide⟩
      have ek : k=k' := parts_unique (Prod.ext (h ⟨2,by decide⟩)
        (Prod.ext (h ⟨3,by decide⟩) (h ⟨4,by decide⟩)))
      rw [ek,en]
    | fork ar l r =>
      rw [placed] at b
      have h : (0:ℕ)=1 := (a.2.2.1 ⟨0,by decide⟩).symm.trans (b.2.2.1 ⟨0,by decide⟩)
      omega
  | fork ar l r il ir =>
    rw [placed] at a
    cases y with
    | tip k n =>
      rw [placed] at b
      have h : (1:ℕ)=0 := (a.2.2.1 ⟨0,by decide⟩).symm.trans (b.2.2.1 ⟨0,by decide⟩)
      omega
    | fork ar' l' r' =>
      rw [placed] at b
      have e : ar=ar' := (a.2.2.1 ⟨7,by decide⟩).symm.trans (b.2.2.1 ⟨7,by decide⟩)
      exact congrArg₂ (Bin.fork ar) (il a.2.2.2.1 b.2.2.2.1) (ir a.2.2.2.2 b.2.2.2.2) |>.trans
        (by rw [e])

variable {a : Arena} {mode : Pass} {done : Finset ℕ} {F q : ℕ}

/-- Recover the exact companion record of every reachable node. -/
theorem companion (clean : Healthy mode a top m done)
    (mem : p ∈ done) (tree : placed a.B a.R top m p x) :
    atRecord mode a.C m p x ∧ children m p done x := by
  obtain ⟨t,ht,hr,hc⟩ := clean.1 p mem
  rw [placed_unique tree ht]
  exact ⟨hr,hc⟩

/-- Re-establish the pointer floor recursively from the directory repair's highReady output. -/
theorem protected_tree (clean : Healthy mode a top m done)
    (floor : DirectoryParseRepair.highReady F done)
    (mem : p ∈ done) (tree : placed a.B a.R top m p x) :
    Placed F a.C m p x := by
  have hp := floor p mem
  have bc : F ≤ NativeContextRead.base a.C p := by unfold NativeContextRead.base;omega
  induction x generalizing p with
  | tip => rw [Placed];exact ⟨hp,bc,trivial⟩
  | fork ar l r il ir =>
    have ch := (companion clean mem tree).2
    rw [children] at ch
    rw [placed] at tree
    rw [Placed]
    refine ⟨hp,bc,il ch.1 tree.2.2.2.1 (floor _ ch.1) ?_,
      ir ch.2 tree.2.2.2.2 (floor _ ch.2) ?_⟩
    · have := floor _ ch.1; unfold NativeContextRead.base; omega
    · have := floor _ ch.2; unfold NativeContextRead.base; omega

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeCompanionReplay NativeContextRead NativeParseInfo NativeLiteralSliceEqual
open OrderedNameTable (Entry)
open NativeMeasuredSplice (rawMass)

variable {R : ℕ} {op : FragmentPass} {name : ParseSymbol → ℕ}
    {inv : ℕ → ParseSymbol} {xs ys : List OrderedNameTable.Entry} {t : Bin}

theorem encoded_append : EncodedRow R op name inv (xs++ys) ↔
    EncodedRow R op name inv xs ∧ EncodedRow R op name inv ys := by
  unfold EncodedRow;exact List.forall_mem_append

theorem encoded_names (enc : EncodedRow R op name inv xs) :
    Names R name inv (symbols inv xs) := by
  intro u hu
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
  have v := enc _ he
  change name (inv e.2)+1 < R ∧ inv (name (inv e.2)) = inv e.2
  rw [v.identified]
  exact ⟨v.bounded,rfl⟩

theorem encoded_mass (enc : EncodedRow R op name inv xs) :
    rawMass xs = (fragmentSpelling (symbols inv xs)).length := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have h := (enc e (by simp)).raw
    have eq := ih (fun z hz => enc z (by simp [hz]))
    unfold rawMass symbols fragmentSpelling at eq ⊢
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append]
    rw [h,eq]

theorem names_faith {ts : List ParseSymbol} (names : Names R name inv ts) :
    Faith name ts := by
  intro x hx y hy eq
  exact (names _ hx).2.symm.trans ((congrArg inv eq).trans (names _ hy).2)

theorem encoded_budget (enc : EncodedRow R op name inv xs) (count : xs.length < R)
    (raw : rawMass xs < R) : Budget R name (symbols inv xs) := by
  have names := encoded_names enc
  exact ⟨by simpa [symbols] using count, (encoded_mass enc) ▸ raw,
    fun _ hx => (names _ hx).1,names_faith names⟩

theorem symbols_word (inv : ℕ → ParseSymbol) (t : Bin) :
    symbols inv t.raw.entries = word inv t := by
  induction t with
  | tip => rfl
  | fork ar l r il ir =>
    simp only [Bin.raw, NativeOrderedLookup.Shape.entries,word]
    unfold symbols at il ir ⊢
    rw [List.map_append,il,ir]

theorem word_nonempty (inv : ℕ → ParseSymbol) (t : Bin) : word inv t ≠ [] := by
  induction t with
  | tip => simp [word]
  | fork ar l r il ir => simp [word,il]

theorem word_length (inv : ℕ → ParseSymbol) (t : Bin) : (word inv t).length = size t := by
  induction t <;> simp_all [word,size]

theorem measure_eq (enc : EncodedRow R op name inv t.raw.entries) :
    summary (kind op) t = numeric op name (word inv t) := by
  induction t with
  | tip k n =>
    have v := enc (k,n) (by simp [Bin.raw,NativeOrderedLookup.Shape.entries])
    have hr : (MeasuredSpliceCompanion.decode k).1 * (MeasuredSpliceCompanion.decode k).2 =
         (inv n).spell.length := v.raw
    have hf : (NativeOrderedLookup.parts k).1 - 1 = flag op (inv n) := v.side
    have hid : name (inv n)=n := v.identified
    have len : (op.apply [inv n]).length = 1 := by
      cases op <;> simp [FragmentPass.apply,runLevel,parseRuns,halfLevel]
    simp [summary,leaf,hr,hf,numeric,word,NativeParseInfo.encode,MeasuredParseEndpoints.info,
      MeasuredParseEndpoints.runPrefix,fragmentSpelling,len,hid]
  | fork ar l r il ir =>
    have hf := names_faith (encoded_names enc)
    rw [symbols_word,word] at hf
    simp only [Bin.raw,NativeOrderedLookup.Shape.entries,encoded_append] at enc
    rw [summary,il enc.1,ir enc.2,word]
    exact numeric_append op name _ _ (word_nonempty _ _) (word_nonempty _ _) hf

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace DynApproxIdx.Main.StringDrivers.Repair
open MeasuredSequence OrderedNameTable SignatureArena

theorem encode_entries (t : Node) : (encode t).raw.entries = t.contents := by
  induction t with
  | leaf x m => cases x; rfl
  | two _ _ _ _ _ il ir =>
    simp only [encode,Bin.raw,NativeOrderedLookup.Shape.entries,Tree.contents,il,ir]
  | three _ _ _ _ _ _ il im ir =>
    simp only [encode,Bin.raw,NativeOrderedLookup.Shape.entries,Tree.contents,il,im,ir,List.append_assoc]

theorem balanced {t : Node} {h : ℕ} (good : Good orderOps h t) :
    NativeContextRead.height (encode t) ≤ 2*h ∧
    2^h ≤ t.contents.length ∧ t.count = t.contents.length := by
  induction good with
  | leaf x => cases x;exact ⟨le_rfl,le_rfl,rfl⟩
  | two ha hb ia ib =>
    simp only [pair,encode,NativeContextRead.height,Tree.contents,List.length_append,Tree.count.eq_2,Tree.count.eq_3,
      Nat.pow_succ]
    omega
  | three ha hb hc ia ib ic =>
    simp only [triple,encode,NativeContextRead.height,Tree.contents,List.length_append,Tree.count.eq_2,Tree.count.eq_3,
      Nat.pow_succ]
    omega

def physicalTree (x : Table) : Option Bin := x.map encode

theorem table_depth {x : Table} (sound : Sound orderOps x) :
    NativeFragmentEndpoint.depth (physicalTree x) ≤ 2 * Nat.log 2 (flatten x).length := by
  cases x with
  | none => exact Nat.zero_le _
  | some t =>
    have h := balanced (sound t (by simp))
    have le := Nat.le_log_of_pow_le (by decide : 1 < 2) h.2.1
    simp only [physicalTree,Option.map_some,NativeFragmentEndpoint.depth,Option.elim_some,
      flatten,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact h.1.trans (Nat.mul_le_mul_left 2 le)

theorem table_count {x : Table} (sound : Sound orderOps x) :
    optCount x=(flatten x).length := by
  cases x with
  | none => rfl
  | some t =>
    have h := balanced (sound t (by simp))
    simpa [optCount,flatten] using h.2.2

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeCompanionReplay NativeNumericFormation
open NativeContextRead (treeAt word numeric size)
open NativeParseInfo (kind)
open RangeTree.RAM

variable {a : Arena} {top q p : ℕ} {op : FragmentPass} {done : Finset ℕ} {t : Bin}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {m : ℕ → ℕ}

/-- A healthy persistent update gives exactly the measured tree used at
LCE endpoints. The bridge does not require recomputing any summaries. -/
theorem measured_tree (arena : Enough a) (hi : top ≤ a.limit) (jobs : a.jobs ≤ q)
    (ok : Healthy (kind op) a top m done) (mem : p ∈ done)
    (tree : placed a.B a.R top m p t) (enc : EncodedRow a.R op name inv t.raw.entries)
    (count : size t < a.R) :
    treeAt a.R a.C q (fun u => numeric op name (word inv u)) m p t := by
  induction t generalizing p with
  | tip k n =>
    have st := (companion ok mem tree).1.2
    rw [measure_eq enc] at st
    rw [treeAt]
    rw [placed] at tree
    have hlo := tree.1
    have hhi := tree.2.1
    unfold Enough MeasuredSpliceCompanion.base at arena
    refine ⟨hlo,by omega,?_,?_,st,?_,count,trivial⟩
    · unfold NativeContextRead.base; omega
    · unfold NativeContextRead.base; omega
    · exact word_length inv _
  | fork ar l r il ir =>
    obtain ⟨rec',ch⟩ := companion ok mem tree
    have st := rec'.2
    rw [measure_eq enc] at st
    rw [treeAt]
    rw [placed] at tree
    have hlo := tree.1
    have hhi := tree.2.1
    have bound := arena
    unfold Enough MeasuredSpliceCompanion.base at bound
    refine ⟨hlo,by omega,?_,?_,st,?_,count,?_⟩
    · unfold NativeContextRead.base; omega
    · unfold NativeContextRead.base; omega
    · exact word_length inv _
    · rw [children] at ch
      simp only [Bin.raw,NativeOrderedLookup.Shape.entries,encoded_append] at enc
      rw [size] at count
      exact ⟨il ch.1 tree.2.2.2.1 enc.1 (by omega),ir ch.2 tree.2.2.2.2 enc.2 (by omega)⟩

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeCompanionReplay NativeNumericFormation
open NativeContextRead (word size)
open NativeParseInfo (kind)
open NativeFragmentEndpoint (depth words Frontier)
open NativeLiteralSliceEqual
open FixedScaleController (PassRow rowAt rowAddress)
open RangeTree.RAM MeasuredSequence OrderedNameTable

variable {a : Arena} {top q F H j D w p : ℕ} {op : FragmentPass} {done old : Finset ℕ}
    {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {s t : NatState}
    {x : Table} {m : ℕ → ℕ} {row : PassRow}

/-- The actual resident descriptor and two proofs needed to use it as
one immutable Shelf node. -/
def Resident (F R H q d : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (m : ℕ → ℕ) (op : FragmentPass) (xs : List ParseSymbol) :=
  ∃ z : Side, Rooted F m z ∧ RowSource R q d name inv op xs z m ∧ depth z.tree ≤ H

def Stored (F R H q d B C top : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (m : ℕ → ℕ) (op : FragmentPass) (xs : List ParseSymbol) :=
  ∃ z : Side, Rooted F m z ∧ RowSource R q d name inv op xs z m ∧ depth z.tree ≤ H ∧
    z.row.companion=C ∧ ∀ u, z.tree=some u → placed B R top m z.row.source u

theorem physical_contents (inv : ℕ → ParseSymbol) (x : Table) :
    words inv (physicalTree x) = symbols inv (flatten x) := by
  cases x with
  | none => rfl
  | some u =>
    simp [words,physicalTree,flatten,← symbols_word,encode_entries]

/-- The row returned by a measured splice already contains all the data
needed by the native literal comparisons. No promise about the completed
directory, nor any arrays for reconstructing it, occurs in the premises. -/
theorem result_row (arena : Enough a) (hi : top+w ≤ a.limit) (jobs : a.jobs ≤ q)
    (floor : DirectoryParseRepair.highReady F done)
    (out : NativeMeasuredSplice.Result (kind op) a top w x done t)
    (sound : Sound orderOps x) (enc : EncodedRow a.R op name inv (flatten x))
    (count : (flatten x).length < a.R) (raw : rawMass (flatten x) < a.R)
    (height : 2*Nat.log 2 (flatten x).length ≤ H)
    (low : 128 ≤ p) (end' : p+5 ≤ q)
    (source : row.source=t.mem 54) (plane : row.companion=a.C)
    (population : row.population=(flatten x).length)
    (mode : row.half=half op) (entry : rowAt t.mem p 0 row) :
    Stored F a.R H q p a.B a.C (top+w) name inv t.mem op (symbols inv (flatten x)) := by
  obtain ⟨_,stored,ready,ok,_⟩ := out
  have cap := arena
  unfold Enough MeasuredSpliceCompanion.base at cap
  have rootFit : row.source < a.R := by
    rw [source]
    cases x with
    | none => rw [optionPlaced] at stored;omega
    | some u =>
      rw [optionPlaced] at stored
      cases eg : encode u <;> rw [eg,placed] at stored <;> omega
  refine ⟨⟨row,physicalTree x,inv⟩,?_,
    ⟨low,end',entry,rootFit,by change row.companion < _;omega,
    by change row.population = _;simp [population,symbols],mode,physical_contents inv x,?_,
    encoded_names enc⟩,(table_depth sound).trans height,plane,?_⟩
  · intro u hu
    change physicalTree x = some u at hu
    cases x with
    | none => contradiction
    | some z =>
      change some (encode z) = some u at hu
      cases hu
      change Placed F row.companion t.mem row.source (encode z)
      rw [source,plane]
      exact protected_tree ok floor ready stored
  · change Frontier a.R row.companion q op inv name t.mem row.source (physicalTree x)
    rw [source,plane]
    have budget := encoded_budget enc count raw
    rw [← physical_contents] at budget
    cases x with
    | none => trivial
    | some u =>
      have eg : EncodedRow a.R op name inv (encode u).raw.entries := by
        rw [encode_entries]
        simpa [flatten] using enc
      have sz : size (encode u) < a.R := by
        rw [← word_length inv]
        exact budget.count
      exact ⟨measured_tree arena hi jobs ok ready stored eg sz,budget⟩

  · intro u hu
    change physicalTree x = some u at hu
    cases x with
    | none => contradiction
    | some z =>
      change some (encode z) = some u at hu
      cases hu
      change placed a.B a.R (top+w) t.mem row.source (encode z)
      rw [source]
      exact stored

/-- The directory repair interface publishes at D+5*j. -/
theorem directory_row (arena : Enough a) (hi : top+w ≤ a.limit) (jobs : a.jobs ≤ q)
    (out : DirectoryParseRepair.Output (kind op) a j H D top w row x old done s t)
    (sound : Sound orderOps x) (enc : EncodedRow a.R op name inv (flatten x))
    (count : (flatten x).length < a.R) (raw : rawMass (flatten x) < a.R)
    (height : 2*Nat.log 2 (flatten x).length ≤ H)
    (low : 128 ≤ D) (end' : D+5*H ≤ q) (floor : F ≤ DirectoryParseRepair.minSource D H)
    (topLow : DirectoryParseRepair.minSource D H ≤ top) (idx : j < H)
    (mode : row.half=half op) (plane : row.companion=a.C) :
    Stored F a.R H q (D+5*j) a.B a.C (top+w) name inv t.mem op (symbols inv (flatten x)) := by
  obtain ⟨_,high,_,_,after',res,_,_⟩ := out
  have b := arena
  unfold Enough MeasuredSpliceCompanion.base at b
  refine result_row (row:={row with source:=t.mem 54,population:=(flatten x).length})
    arena hi jobs (fun p hp => floor.trans (high p hp)) res sound enc count raw height
    (by omega) (by omega) rfl plane rfl mode ?_
  simpa only [rowAt,rowAddress,Nat.mul_zero,Nat.add_zero] using after'.2.2.2.2

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open MeasuredSequence OrderedNameTable

variable {x y : Node} {h : ℕ}

theorem good_height (g : Good orderOps h x) : x.height=h := by
  induction g with
  | leaf => rfl
  | two _ _ il ir => simp [pair,MeasuredSequence.Tree.height.eq_2,MeasuredSequence.Tree.height.eq_3,il]
  | three _ _ _ il im ir => simp [triple,MeasuredSequence.Tree.height.eq_2,MeasuredSequence.Tree.height.eq_3,il]

theorem spine_right (f : ℕ) (g : Good orderOps (h+f) x) (k : Good orderOps h y) :
    (spine orderOps false f x y).good orderOps (h+f) ∧
    (spine orderOps false f x y).contents false = x.contents ++ y.contents := by
  induction f generalizing x with
  | zero => exact ⟨⟨g,k⟩,rfl⟩
  | succ f ih =>
    cases g with
    | @two _ a b ga gb =>
      have rec' := ih gb
      cases e : spine orderOps false f b y with
      | one z =>
        rw [e] at rec'
        simp only [Pack.good,Pack.contents,oriented,Bool.false_eq_true,if_false] at rec'
        simp only [pair,spine,Bool.false_eq_true,if_false,e,pairAt,Pack.good,
          Pack.contents,oriented,Tree.contents,rec'.2,List.append_assoc]
        exact ⟨.two ga rec'.1,trivial⟩
      | two z u =>
        rw [e] at rec'
        simp only [Pack.good,Pack.contents,oriented,Bool.false_eq_true,if_false] at rec'
        simp only [pair,spine,Bool.false_eq_true,if_false,e,tripleAt,Pack.good,
          Pack.contents,oriented,triple,Tree.contents,List.append_assoc,rec'.2]
        exact ⟨.three ga rec'.1.1 rec'.1.2,trivial⟩
    | @three _ a b c ga gb gc =>
      have rec' := ih gc
      cases e : spine orderOps false f c y with
      | one z =>
        rw [e] at rec'
        simp only [Pack.good,Pack.contents,oriented,Bool.false_eq_true,if_false] at rec'
        simp only [triple,spine,Bool.false_eq_true,if_false,e,tripleAt,Pack.good,
          Pack.contents,oriented,Tree.contents,rec'.2,List.append_assoc]
        exact ⟨.three ga gb rec'.1,trivial⟩
      | two z u =>
        rw [e] at rec'
        simp only [Pack.good,Pack.contents,oriented,Bool.false_eq_true,if_false] at rec'
        simp only [triple,spine,Bool.false_eq_true,if_false,e,pairAt,Pack.good,
          Pack.contents,oriented,pair,Tree.contents,List.append_assoc,rec'.2]
        exact ⟨⟨.two ga gb,.two rec'.1.1 rec'.1.2⟩,trivial⟩

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open MeasuredSequence OrderedNameTable

variable {x y : Node} {h : ℕ}

def backwards : Pack OrderedNameTable.Entry Measure → List OrderedNameTable.Entry
  | .one a => a.contents
  | .two a b => b.contents ++ a.contents

theorem spine_left (f : ℕ) (g : Good orderOps (h+f) x) (k : Good orderOps h y) :
    (spine orderOps true f x y).good orderOps (h+f) ∧
    backwards (spine orderOps true f x y) = y.contents ++ x.contents := by
  induction f generalizing x with
  | zero => exact ⟨⟨g,k⟩,rfl⟩
  | succ f ih =>
    cases g with
    | @two _ a b ga gb =>
      have rec' := ih ga
      cases e : spine orderOps true f a y with
      | one z =>
        rw [e] at rec'
        simp only [Pack.good,backwards] at rec'
        simp only [pair,spine,if_true,e,pairAt,Pack.good,backwards,Tree.contents,
          rec'.2,List.append_assoc]
        exact ⟨.two rec'.1 gb,trivial⟩
      | two z u =>
        rw [e] at rec'
        simp only [Pack.good,backwards] at rec'
        simp only [pair,spine,if_true,e,tripleAt,Pack.good,backwards,triple,Tree.contents,
          rec'.2,List.append_assoc]
        exact ⟨.three rec'.1.2 rec'.1.1 gb,trivial⟩
    | @three _ a b c ga gb gc =>
      have rec' := ih ga
      cases e : spine orderOps true f a y with
      | one z =>
        rw [e] at rec'
        simp only [Pack.good,backwards] at rec'
        simp only [triple,spine,if_true,e,tripleAt,Pack.good,backwards,
          Tree.contents,rec'.2,List.append_assoc]
        exact ⟨.three rec'.1 gb gc,trivial⟩
      | two z u =>
        rw [e] at rec'
        simp only [Pack.good,backwards] at rec'
        simp only [triple,spine,if_true,e,pairAt,Pack.good,backwards,pair,
          Tree.contents,rec'.2,List.append_assoc]
        exact ⟨⟨.two gb gc,.two rec'.1.2 rec'.1.1⟩,trivial⟩

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open MeasuredSequence OrderedNameTable

variable {x y : Node} {h : ℕ} {u v : Table} {a b : List OrderedNameTable.Entry}

def Rep (t : Table) (xs : List OrderedNameTable.Entry) := Sound orderOps t ∧ flatten t = xs

theorem rep_node (g : Good orderOps h x) : Rep (some x) x.contents := by
  refine ⟨?_, by simp [flatten]⟩
  intro z hz
  obtain rfl := Option.mem_some_iff.mp hz
  rw [good_height g];exact g

theorem rep_none : Rep none [] := by simp [Rep,Sound,flatten]

theorem join_rep (g : Good orderOps x.height x) (k : Good orderOps y.height y) :
    Rep (some (MeasuredSequence.join orderOps x y)) (x.contents ++ y.contents) := by
  unfold MeasuredSequence.join
  split
  · rename_i e
    have hh : Good orderOps (y.height+(x.height-y.height)) x := by
      rwa [Nat.add_sub_of_le e]
    have pair := spine_right _ hh k
    cases eq : spine orderOps false (x.height-y.height) x y with
    | one a =>
      rw [eq] at pair
      rw [← pair.2]
      exact rep_node pair.1
    | two a b =>
      rw [eq] at pair
      rw [← pair.2]
      exact rep_node (Good.two pair.1.1 pair.1.2)
  · rename_i e
    have hh : Good orderOps (x.height+(y.height-x.height)) y := by
      rwa [Nat.add_sub_of_le (by omega : x.height ≤ y.height)]
    have pair := spine_left _ hh g
    cases eq : spine orderOps true (y.height-x.height) y x with
    | one a =>
      rw [eq] at pair
      rw [← pair.2]
      exact rep_node pair.1
    | two a b =>
      rw [eq] at pair
      rw [← pair.2]
      exact rep_node (Good.two pair.1.2 pair.1.1)

theorem rep_cat (left : Rep u a) (right : Rep v b) :
    Rep (cat orderOps u v) (a++b) := by
  obtain ⟨l,rfl⟩ := left
  obtain ⟨r,rfl⟩ := right
  cases u with
  | none => exact ⟨r,rfl⟩
  | some x =>
    cases v with
    | none => simp [cat,Rep,l,flatten]
    | some y =>
      simpa [cat,flatten] using join_rep (l x (by simp)) (r y (by simp))

theorem rep_pair (hx : Good orderOps h x) (hy : Good orderOps h y) :
    Rep (some (pair orderOps x y)) (x.contents ++ y.contents) := rep_node (.two hx hy)

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open MeasuredSequence OrderedNameTable

variable {x : Node} {h n : ℕ} {u v t : Table} {a b : List OrderedNameTable.Entry}

def Cut (xs : List OrderedNameTable.Entry) (n : ℕ) (z : Table × Table) :=
  Rep z.1 (xs.take n) ∧ Rep z.2 (xs.drop n)

theorem cut_before {z : Table × Table} (cut : Cut a n z) (right : Rep t b)
    (pos : n ≤ a.length) : Cut (a++b) n (z.1,cat orderOps z.2 t) := by
  unfold Cut
  rw [List.take_append_of_le_length pos,List.drop_append_of_le_length pos]
  exact ⟨cut.1,rep_cat cut.2 right⟩

theorem cut_after {z : Table × Table} (left : Rep t a) (cut : Cut b (n-a.length) z)
    (pos : a.length ≤ n) : Cut (a++b) n (cat orderOps t z.1,z.2) := by
  unfold Cut
  rw [List.take_append,List.drop_append,List.take_of_length_le pos,List.drop_eq_nil_of_le pos,List.nil_append]
  exact ⟨rep_cat left cut.1,cut.2⟩

theorem split_rep (g : Good orderOps h x) (i : ℕ) :
    Cut x.contents i (MeasuredSequence.split orderOps x i) := by
  induction g generalizing i with
  | leaf e =>
    cases i with
    | zero => exact ⟨rep_none,rep_node (.leaf _)⟩
    | succ i =>
      simpa [Cut,MeasuredSequence.split,tip,MeasuredSequence.Tree.contents] using
        (show Rep (some (tip orderOps e)) [e] ∧ Rep none [] from ⟨rep_node (.leaf _),rep_none⟩)
  | @two h a b ga gb ia ib =>
    have ea := (balanced ga).2.2
    rw [pair,MeasuredSequence.split,MeasuredSequence.Tree.contents]
    split
    · exact cut_before (ia i) (rep_node gb) (by omega)
    · rw [ea]
      exact cut_after (rep_node ga) (ib _) (by omega)
  | @three h a b c ga gb gc ia ib ic =>
    have ea := (balanced ga).2.2
    have eb := (balanced gb).2.2
    rw [triple,MeasuredSequence.split,MeasuredSequence.Tree.contents]
    split
    · rw [List.append_assoc]
      exact cut_before (ia i) (rep_pair gb gc) (by omega)
    · split
      · rw [ea]
        exact cut_before (cut_after (rep_node ga) (ib _) (by omega)) (rep_node gc)
          (by rw [List.length_append];omega)
      · rw [show i-a.count-b.count=i-(a.contents++b.contents).length by rw [List.length_append];omega]
        exact cut_after (rep_pair ga gb) (ic _) (by rw [List.length_append];omega)

theorem divide_rep (g : Rep u a) (i : ℕ) : Cut a i (divide orderOps u i) := by
  obtain ⟨ok,rfl⟩ := g
  cases u with
  | none => simp [Cut,divide,flatten,rep_none]
  | some t => simpa [divide,flatten] using split_rep (ok t (by simp)) i

theorem splice_rep (left : Rep u a) (repl : Rep v b) (i n : ℕ) :
    Rep (splice orderOps u i n v) (a.take i ++ b ++ a.drop (i+n)) := by
  have first := divide_rep left i
  have second := divide_rep first.2 n
  have ans := rep_cat (rep_cat first.1 repl) second.2
  simpa only [splice,List.drop_drop] using ans

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open MeasuredSequence OrderedNameTable NativeReplacementTree SignatureArena
open NativeMeasuredSplice (rawMass)

variable {R i n : ℕ} {op : FragmentPass} {name : ParseSymbol → ℕ}
    {inv : ℕ → ParseSymbol} {x : Table} {rs : List Row}
    {width : ℕ → ℕ} {side : ℕ → Bool}

/-- The implementation prepends rows by zero-length prefix splices, with
the result in the same order as the input buffer. -/
theorem build_rep (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) :
    Rep (build width side rs) (rs.map (entry width side)) := by
  induction rs with
  | nil => exact rep_none
  | cons r rs ih =>
    have one : Rep (some (tip orderOps (entry width side r))) [entry width side r] :=
      rep_node (.leaf _)
    simpa [build,prepend] using splice_rep ih one 0 0

theorem patch_rep (stable : Sound orderOps x) (i n : ℕ)
    (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) :
    Rep (patch x i n width side rs)
      (cutPaste (flatten x) (rs.map (entry width side)) i n) :=
  splice_rep ⟨stable,rfl⟩ (build_rep width side rs) i n

theorem patch_symbols (stable : Sound orderOps x) (i n : ℕ)
    (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) (inv : ℕ → ParseSymbol) :
    symbols inv (flatten (patch x i n width side rs)) =
      cutPaste (symbols inv (flatten x)) (rs.map fun r => inv r.2) i n := by
  rw [(patch_rep stable i n width side rs).2]
  simp [symbols,cutPaste,List.map_take,List.map_drop,Function.comp_def,entry]

theorem patch_encoded (stable : Sound orderOps x) (i n : ℕ)
    (old : EncodedRow R op name inv (flatten x))
    (new : EncodedRow R op name inv (rs.map (entry width side))) :
    EncodedRow R op name inv (flatten (patch x i n width side rs)) := by
  rw [(patch_rep stable i n width side rs).2]
  unfold cutPaste
  rw [encoded_append,encoded_append]
  exact ⟨⟨fun e he => old _ (List.mem_of_mem_take he),new⟩,fun e he => old _ (List.mem_of_mem_drop he)⟩

theorem patch_count (stable : Sound orderOps x) (i n : ℕ)
    (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) :
    (flatten (patch x i n width side rs)).length ≤ optCount x+rs.length := by
  rw [(patch_rep stable i n width side rs).2,table_count stable]
  simp only [cutPaste,List.length_append,List.length_take,List.length_drop,List.length_map]
  omega

theorem mass_append (a b : List OrderedNameTable.Entry) :
    rawMass (a ++ b) = rawMass a + rawMass b := by
  simp [rawMass]

theorem patch_mass (stable : Sound orderOps x) (i n : ℕ)
    (width : ℕ → ℕ) (side : ℕ → Bool) (rs : List Row) :
    rawMass (flatten (patch x i n width side rs)) ≤
      rawMass (flatten x)+rawMass (rs.map (entry width side)) := by
  rw [(patch_rep stable i n width side rs).2]
  unfold cutPaste
  have eq (a : List OrderedNameTable.Entry) (d : ℕ) :
      rawMass (a.take d)+rawMass (a.drop d)=rawMass a := by
    rw [← mass_append,List.take_append_drop]
  have h := eq (flatten x) i
  have g := eq ((flatten x).drop i) n
  rw [List.drop_drop] at g
  rw [mass_append,mass_append]
  omega

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeReplacementTree NativeParseInfo NumericParsePass
open MeasuredSpliceCompanion (decode)
open NativeOrderedLookup (parts)

variable {R B bit : ℕ} {op : FragmentPass} {name : ParseSymbol → ℕ}
  {inv : ℕ → ParseSymbol} {rs : List Row} {width : ℕ → ℕ} {side : ℕ → Bool}

theorem power_len (x : ParseSymbol) (n : ℕ) :
    (ParseSymbol.power x n).spell.length = n*x.spell.length := by
  rw [ParseSymbol.spell]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem span (inv : ℕ → ParseSymbol) (r : Row)
    (wd : WidthOK width inv r.1) :
    arity r * unitWidth width r = (decodes inv r.1).spell.length := by
  rcases r with ⟨item,n⟩
  cases item with
  | keep i => simp [arity,unitWidth,decodes];exact wd
  | make k =>
    cases k with
    | letter x => rfl
    | power i j => simp [arity,unitWidth,decodes,power_len,show width i = (inv i).spell.length from wd]
    | pair i j => simp only [WidthOK] at wd
                  simp [arity,unitWidth,decodes,wd.1,wd.2,ParseSymbol.spell]

theorem replacement_key (r : Row) (ready : readyAt R B bit width side r)
    (id : name (inv r.2)=r.2)
    (symbol : inv r.2=decodes inv r.1)
    (wd : WidthOK width inv r.1)
    (mark : (if side r.2 then 1 else 0)=flag op (inv r.2)) :
    ValidKey R op name inv (entry width side r) := by
  refine ⟨id,ready.2.1,?_,?_⟩
  · have h := span inv r wd
    unfold entry
    simp only [symbol,MeasuredSpliceCompanion.decode]
    split <;> exact h
  · unfold entry
    split
    · rename_i h; rw [if_pos h] at mark; exact mark
    · rename_i h; rw [if_neg h] at mark; exact mark

theorem replacement_encoded (ready : ∀r∈rs,readyAt R B bit width side r)
    (id : ∀ r ∈ rs, name (inv r.2)=r.2)
    (symbol : ∀ r ∈ rs, inv r.2=decodes inv r.1)
    (wd : ∀ r ∈ rs, WidthOK width inv r.1)
    (mark : ∀ r ∈ rs, (if side r.2 then 1 else 0)=flag op (inv r.2)) :
    EncodedRow R op name inv (rs.map (entry width side)) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact replacement_key _ (ready _ hr) (id _ hr) (symbol _ hr) (wd _ hr) (mark _ hr)

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeReplacementTree
open NativeParseInfo (kind flag)
open NativeLiteralSliceEqual
open FixedScaleController (PassRow)
open RangeTree.RAM MeasuredSequence OrderedNameTable

variable {a : Arena} {top q H j D w p U i n : ℕ} {op : FragmentPass} {done old : Finset ℕ}
    {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {s t : NatState}
    {x : Table} {row : PassRow} {width : ℕ → ℕ} {side : ℕ → Bool} {rs : List Row}

/-- Inherit every capacity bound from the pre-edit directory contract.
The output tree is the concrete splice. Its balance, depth, raw mass,
spelling, name consistency and LCE companion proof are conclusions. -/
theorem incremental_stored (pre : DirectoryParseRepair.Input (kind op) a j H D top U p row x i n width side rs old s)
    (jobs : a.jobs ≤ q) (mode : row.half=half op)
    (enc : EncodedRow a.R op name inv (flatten x))
    (fresh : NewRows op name inv width side rs)
    (hi : top+w ≤ a.limit)
    (post : DirectoryParseRepair.Output (kind op) a j H D top w row
       (patch x i n width side rs) old done s t) :
    let y := patch x i n width side rs
    let xs := cutPaste (symbols inv (flatten x)) (rs.map fun r => inv r.2) i n
    Sound orderOps y ∧ EncodedRow a.R op name inv (flatten y) ∧
    symbols inv (flatten y) = xs ∧
    Stored (DirectoryParseRepair.minSource D H) a.R H q (D+5*j) a.B a.C (top+w) name inv t.mem op xs := by
  have ok := (patch_rep pre.sound i n width side rs).1
  have en := patch_encoded pre.sound i n enc
    (replacement_encoded pre.entries fresh.identified fresh.decoded fresh.lengths fresh.bits)
  have id := patch_symbols pre.sound i n width side rs inv
  refine ⟨ok,en,id,?_⟩
  rw [← id]
  have arena := pre.arena
  have height : 2*Nat.log 2 (flatten (patch x i n width side rs)).length ≤ H := by
    rw [pre.heightBudget]
    apply le_trans _ pre.height
    exact Nat.mul_le_mul_left 2 (Nat.log_mono_right
      ((patch_count pre.sound i n width side rs).trans (Nat.le_succ _)))
  have d := pre.directory
  have fl := pre.floor
  unfold DirectoryParseRepair.minSource at fl
  have aa := arena
  unfold Enough MeasuredSpliceCompanion.base at aa
  exact directory_row arena hi jobs post ok en
    ((patch_count pre.sound i n width side rs).trans_lt pre.count)
    ((patch_mass pre.sound i n width side rs).trans_lt pre.text)
    height (by omega) (by omega) (le_refl _)
    pre.floor pre.ordinal mode pre.modeCompanion

theorem place_lower {u : Bin} {f g C : ℕ} {m : ℕ → ℕ} (le : f ≤ g) (h : Placed g C m p u) :
    Placed f C m p u := by
  induction u generalizing p with
  | tip =>
    rw [Placed] at h ⊢
    exact ⟨le.trans h.1,le.trans h.2.1,trivial⟩
  | fork _ _ _ l r =>
    rw [Placed] at h ⊢
    exact ⟨le.trans h.1,le.trans h.2.1,l h.2.2.1,r h.2.2.2⟩

theorem Stored.resident {f g B R C d : ℕ} {m : ℕ → ℕ} {xs : List ParseSymbol}
    (h : Stored g R H q d B C top name inv m op xs) (le : f ≤ g) :
    Resident f R H q d name inv m op xs := by
  obtain ⟨z,r,row,low,_⟩ := h
  exact ⟨z,fun u hu => place_lower le (r u hu),row,low⟩

theorem incremental (pre : DirectoryParseRepair.Input (kind op) a j H D top U p row x i n width side rs old s)
    (jobs : a.jobs ≤ q) (mode : row.half=half op)
    (enc : EncodedRow a.R op name inv (flatten x))
    (fresh : NewRows op name inv width side rs)
    (alloc : w ≤ NativeCompiledParseEdit.allocated x i n width side rs)
    (post : DirectoryParseRepair.Output (kind op) a j H D top w row
       (patch x i n width side rs) old done s t) :
    let y := patch x i n width side rs
    let xs := cutPaste (symbols inv (flatten x)) (rs.map fun r => inv r.2) i n
    Sound orderOps y ∧ EncodedRow a.R op name inv (flatten y) ∧
    symbols inv (flatten y) = xs ∧
    Resident D a.R H q (D+5*j) name inv t.mem op xs := by
  obtain ⟨snd,en,id,res⟩ := incremental_stored pre jobs mode enc fresh ((Nat.add_le_add_left alloc top).trans pre.capacity) post
  exact ⟨snd,en,id,res.resident (by unfold DirectoryParseRepair.minSource;omega)⟩

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeReplacementTree
open NativeParseInfo (kind)
open NativeContextRead (base)
open FixedScaleController (PassRow rowAt rowAddress header)
open RangeTree.RAM MeasuredSequence OrderedNameTable
open DirectoryParseRepair (minSource passCell)

theorem small : ∀ i ∈ registers ∪ regs ∪ ({50,51,52,53,57,58,60} : Finset ℕ), i < 128 := by
  decide

variable {a : Arena} {top q H j D w p U i n : ℕ} {op : FragmentPass} {done old : Finset ℕ}
    {s t : NatState} {x y : Table} {row : PassRow} {width : ℕ → ℕ} {side : ℕ → Bool} {rs : List Row}

theorem outside (r : ℕ) (lo : 128 ≤ r) (hi : r < a.jobs)
    (src : r < top ∨ top+w ≤ r) (cmp : r < base a.C top ∨ base a.C (top+w) ≤ r) :
    ¬NativeCompiledParseEdit.changed a top (top+w) r := by
  have h : r ∉ registers ∪ regs ∪ ({50,51,52,53,57,58,60} : Finset ℕ) :=
    fun e => Nat.not_lt_of_ge lo (small r e)
  simp only [Finset.mem_union, not_or] at h
  unfold NativeCompiledParseEdit.changed NativeMeasuredSplice.touched
  change ¬ (_ ∨ _)
  exact fun e => e.elim (fun f => f.elim h.1.1 (fun g =>
    g.elim (fun z => by omega) (fun u => u.elim (fun z => by
      change base a.C top ≤ r ∧ r < base a.C (top+w) at z
      omega) (fun z => by omega)))) (fun f => f.elim h.1.2 h.2)

theorem output_clean
    (pre : DirectoryParseRepair.Input (kind op) a j H D top U p row x i n width side rs old s)
    (plane : Plane U a.C) (cap : top+w ≤ U)
    (post : DirectoryParseRepair.Output (kind op) a j H D top w row y old done s t) :
    Clean (minSource D H) top U s.mem t.mem := by
  have h := post.2.2.2.2.2.2.2
  have directory := pre.directory
  have ordinal := pre.ordinal
  have floor := pre.floor
  have jobs := pre.jobs
  have keep : ∀ r, minSource D H ≤ r → r < a.jobs →
      (r < top ∨ top+w ≤ r) → (r < base a.C top ∨ base a.C (top+w) ≤ r) → t.mem r = s.mem r := by
    intro r hr hj src cmp
    unfold minSource at hr
    unfold rowAddress passCell header at h
    exact h r (by omega) (by omega) (by omega) (by omega) (by omega)
      (outside r (by omega) hj src cmp)
  unfold minSource at floor
  constructor
  · intro r lo hi
    apply keep _ lo (by omega) (.inl hi)
    unfold base; unfold Plane at plane
    omega
  · intro C hc r lo hi
    simp only [base,minSource] at lo hi
    unfold Plane at hc plane
    apply keep <;> first | omega | (simp only [base,minSource]; omega)

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeContextRead (base treeAt)
open SignatureArena (Bin placed)
open NativeLiteralSliceEqual
open NativeFragmentEndpoint (Frontier depth)
open FixedScaleController (rowAt rowAddress)
open DirectoryParseRepair (minSource)
variable {B C L R q p top last U : ℕ} {m m' : ℕ → ℕ} {u : Bin}
  {f : Bin → NativeParseInfo.Summary}

/-- Old path-copied record fields survive appending source and companion blocks. -/
theorem stay (clean : Clean L top U m m') (pl : Plane U C) (grow : top ≤ last)
    (lo : Placed L C m p u) (hi : placed B R top m p u)
    (tr : treeAt R C q f m p u) :
    Placed L C m' p u ∧ placed B R last m' p u ∧ treeAt R C q f m' p u := by
  induction u generalizing p with
  | tip =>
    rw [treeAt] at tr ⊢
    rw [Placed] at lo ⊢
    rw [placed] at hi ⊢
    obtain ⟨plow,phigh,blo,bhi,st,rest⟩ := tr
    obtain ⟨ll,lb,_⟩ := lo
    obtain ⟨low,high,fields,prop⟩ := hi
    refine ⟨⟨ll,lb,trivial⟩,⟨low,high.trans grow,?_,prop⟩,plow,phigh,blo,bhi,?_,rest⟩
    · intro i
      rw [clean.1 (p+i.val) (by omega) (by omega),clean.1 (p+5) (by omega) (by omega),
         clean.1 (p+6) (by omega) (by omega)]
      exact fields i
    · intro i bound
      have le : i < 9 := bound
      simp only [base]
      rw [clean.2 C pl _ (by unfold base;omega) (by unfold base;omega)]
      exact st i bound
  | fork _ a b l r =>
    rw [treeAt] at tr ⊢
    rw [Placed] at lo ⊢
    rw [placed] at hi ⊢
    obtain ⟨plow,phigh,blo,bhi,st,ct,sz,al,ar⟩ := tr
    obtain ⟨ll,lb,pa,pb⟩ := lo
    obtain ⟨low,high,fields,fa,fb⟩ := hi
    obtain ⟨la,lf,lt⟩ := l pa fa al
    obtain ⟨ra,rf,rt⟩ := r pb fb ar
    rw [clean.1 (p+5) (by omega) (by omega),clean.1 (p+6) (by omega) (by omega)]
    refine ⟨⟨ll,lb,la,ra⟩,⟨low,high.trans grow,?_,lf,rf⟩,plow,phigh,blo,bhi,?_,ct,sz,lt,rt⟩
    · intro i
      rw [clean.1 (p+i.val) (by omega) (by omega)]
      exact fields i
    · intro i bound
      have le : i < 9 := bound
      simp only [base]
      rw [clean.2 C pl _ (by unfold base;omega) (by unfold base;omega)]
      exact st i bound

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena (Bin placed)
open NativeLiteralSliceEqual
open NativeFragmentEndpoint (Frontier depth)
open FixedScaleController (rowAt rowAddress PassRow)
open DirectoryParseRepair (minSource)
variable {D B C L R H q j i top last U : ℕ} {m m' : ℕ → ℕ}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {op : FragmentPass} {xs : List ParseSymbol}

/-- Preservation needs only the earlier directory record, the old source
records, and the corresponding companion plane. -/
theorem Stored.keep (h : Stored L R H q (D+5*i) B C top name inv m op xs)
    (clean : Clean L top U m m') (pl : Plane U C) (grow : top ≤ last)
    (record : ∀ r : PassRow, rowAt m D i r → rowAt m' D i r) :
    Stored L R H q (D+5*i) B C last name inv m' op xs := by
  obtain ⟨z,root,row,low,e,stored⟩ := h
  have both : Frontier R z.row.companion q op z.decode name m' z.row.source z.tree ∧
      Rooted L m' z ∧ (∀ u, z.tree=some u → placed B R last m' z.row.source u) := by
    have tr := row.tree
    cases eq : z.tree with
    | none =>
      refine ⟨trivial, ?_, ?_⟩
      · intro u hu;rw [eq] at hu;cases hu
      · intro u hu;cases hu    | some u =>
      rw [eq] at tr
      obtain ⟨r,st,t⟩ := stay clean (show Plane U z.row.companion by rwa [e])
        grow (root _ eq) (stored _ eq) tr.1
      exact ⟨⟨t,tr.2⟩,by intro v hv;rw [eq] at hv;cases hv;exact r,
        by intro v hv;cases hv;exact st⟩
  refine ⟨z,both.2.1,⟨row.low,row.endRow,?_,row.rootFit,row.planeFit,row.population,row.mode,
    row.content,both.1,row.names⟩,low,e,both.2.2⟩
  simpa only [rowAt,rowAddress,Nat.mul_zero,Nat.add_zero] using record z.row
    (by simpa only [rowAt,rowAddress,Nat.mul_zero,Nat.add_zero] using row.entry)

/-- A record which can be reused across successive directory edits. -/
def Live (D H R q U top i : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (m : ℕ → ℕ) (op : FragmentPass) (xs : List ParseSymbol) :=
  ∃ B C, Plane U C ∧ Stored (minSource D H) R H q (D+5*i) B C top name inv m op xs

theorem Live.keep (h : Live D H R q U top i name inv m op xs)
    (clean : Clean (minSource D H) top U m m') (grow : top ≤ last)
    (record : ∀ r : PassRow, rowAt m D i r → rowAt m' D i r) :
    Live D H R q U last i name inv m' op xs := by
  obtain ⟨B,C,pl,st⟩ := h
  exact ⟨B,C,pl,st.keep clean pl grow record⟩

theorem Live.resident (h : Live D H R q U top i name inv m op xs) :
    Resident D R H q (D+5*i) name inv m op xs := by
  obtain ⟨_,_,_,st⟩ := h
  exact st.resident (by unfold minSource;omega)

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open SignatureArena NativeMeasuredSplice NativeReplacementTree
open NativeParseInfo (kind)
open NativeLiteralSliceEqual (half)
open FixedScaleController (rowAt rowAddress PassRow)
open DirectoryParseRepair (minSource)
open RangeTree.RAM MeasuredSequence OrderedNameTable

variable {D H R q U top last stop i j w n p : ℕ} {m m' m'' : ℕ → ℕ}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {op : FragmentPass} {xs : List ParseSymbol}
  {a : Arena} {row : PassRow} {s t : NatState} {x : Table} {old done : Finset ℕ}
  {width : ℕ → ℕ} {side : ℕ → Bool} {rs : List Row}

theorem Prefix.refl : Prefix D H U top top j m m :=
  ⟨le_refl _, ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ h => h⟩

theorem Prefix.trans (f : Prefix D H U top last j m m') (g : Prefix D H U last stop j m' m'') :
    Prefix D H U top stop j m m'' := by
  have up := f.grow
  refine ⟨up.trans g.grow,⟨?_,?_⟩,fun i ij ih r e => g.record i ij ih r (f.record i ij ih r e)⟩
  · intro k lo hi
    exact (g.clean.1 k lo (hi.trans_le up)).trans (f.clean.1 k lo hi)
  · intro C cp k lo hi
    apply Eq.trans (g.clean.2 C cp k lo _)
    · exact f.clean.2 C cp k lo hi
    · unfold NativeContextRead.base at hi ⊢;omega

theorem Prefix.shrink (h : Prefix D H U top last j m m') (le : i ≤ j) :
    Prefix D H U top last i m m' :=
  ⟨h.grow,h.clean,fun k ki => h.record k (ki.trans_le le)⟩

theorem Prefix.preserve (f : Prefix D H U top last j m m')
    (h : Live D H R q U top i name inv m op xs) (ij : i < j) (ih : i < H) :
    Live D H R q U last i name inv m' op xs :=
  h.keep f.clean f.grow (f.record i ij ih)

theorem Step.produces (h : Step D H R q U top last j name inv op xs s t) :
    j < H ∧ last ≤ U ∧ Prefix D H U top last j s.mem t.mem ∧
    Live D H R q U last j name inv t.mem op xs := by
  cases h with
  | edit pre radix jobs mode plane enc fresh eq size cap post =>
    subst last R xs
    have st := incremental_stored pre jobs mode enc fresh (by rw [pre.heapSize];exact cap) post
    refine ⟨pre.ordinal,cap,⟨Nat.le_add_right _ _,output_clean pre plane cap post,?_⟩,
      _,_,plane,st.2.2.2⟩
    intro i ij ih
    exact post.2.2.2.2.2.2.1 i ih (ne_of_lt ij)

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeLiteralSliceEqual
open FixedScaleController (rowAt rowAddress PassRow)
open DirectoryParseRepair (minSource)
open RangeTree.RAM

variable {D H R q U top last stop j tag : ℕ} {s t v : NatState}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {ops : List FragmentPass} {xs : List ParseSymbol}

theorem Walk.frame (h : Walk D H R q U name inv j top last ops xs s t) :
    Prefix D H U top last j s.mem t.mem := by
  induction h with
  | done fr => exact fr
  | next prep com _ ih =>
    exact prep.trans (com.produces.2.2.1.trans (ih.shrink (Nat.le_succ _)))

theorem Walk.bound (h : Walk D H R q U name inv j top last ops xs s t) (hj : j ≤ H) :
    j+ops.length ≤ H := by
  induction h with
  | done => simpa
  | next _ com _ ih =>
    have le := ih com.produces.1
    rw [List.length_cons]
    omega

theorem Walk.toShelf (h : Walk D H R q U name inv j top last ops xs s t)
    (tail : Prefix D H U last stop (j+ops.length) t.mem v.mem)
    (lo : D ≤ tag) (term : Terminal R q tag name inv (finish ops xs) v.mem) :
    Shelf D R H q tag name inv v.mem (D+5*j) xs ops := by
  induction h with
  | done => exact .last lo term
  | @next j top start mid last op ops xs s u w t prep com rest ih =>
    have il := com.produces.1
    have up := com.produces.2.2.2
    have old := rest.frame.preserve up (Nat.lt_succ_self j) il
    rw [List.length_cons] at tail
    obtain ⟨a,root,row,low⟩ := (tail.preserve old (by omega) il).resident
    refine .step (by omega) root row low ?_
    rw [show D+5*j+5=D+5*(j+1) by omega]
    exact ih (by rwa [show j+1+ops.length=j+(ops.length+1) by omega]) term

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeLiteralSliceEqual (Names Terminal topTag)
open FixedScaleController (rowAt rowAddress PassRow header)
open DirectoryParseRepair (minSource loadWord)
open NativePublishTerminalParse (terminal codeOf)
open RangeTree.RAM

theorem seal_room : sealTag.room := by simp [sealTag,Cmd.room,loadWord,Expr.need] <;> decide

variable {D H R q U top last j : ℕ} {s t : NatState}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {ops : List FragmentPass} {xs : List ParseSymbol}

theorem put_tag {v : ℕ} : Prefix D H U top top j s.mem (s.put (tag D H) v).mem := by
  have keep (i : ℕ) (ne : i ≠ tag D H) : (s.put (tag D H) v).mem i = s.mem i :=
    Function.update_of_ne ne _ _
  refine ⟨le_refl _,⟨?_,?_⟩,?_⟩
  · intro i lo _
    apply keep
    unfold minSource at lo;unfold tag;omega
  · intro C _ i lo _
    apply keep
    unfold NativeContextRead.base minSource at lo;unfold tag;omega
  · intro i _ ih row before k
    have ne : rowAddress D i+k.val ≠ tag D H := by unfold rowAddress tag;omega
    exact (keep _ ne).trans (before k)

theorem code_eq (xs : List ParseSymbol) (name : ParseSymbol → ℕ) :
    codeOf (xs.map name)=topTag name xs := by cases xs <;> rfl

theorem code_small (pos : 0 < R) (names : Names R name inv xs) : codeOf (xs.map name) < R := by
  cases xs with
  | nil => exact pos
  | cons x xs => exact (names x (by simp)).1

theorem seal_eval (low : 160 ≤ D) (high : tag D H < q) (lim : q ≤ R)
    (one : xs.length ≤ 1) (names : Names R name inv xs) (h : Header D H name xs s) :
    ∃ t, BEval R sealTag s 1 t ∧ Terminal R q (tag D H) name inv xs t.mem ∧
      Prefix D H U top top j s.mem t.mem ∧ t.input=s.input ∧ t.output=s.output ∧
      ∀ i, i ≠ tag D H → t.mem i=s.mem i := by
  unfold tag at high
  have tagFit : s.mem terminal < R := by rw [h.code];exact code_small (by omega) names
  have addr : (loadWord (header+4)+5*loadWord (header+5)).eval s.mem=tag D H := by
    change s.mem (header+4)+5*s.mem (header+5)=D+5*H
    rw [h.directory,h.length]
  have size : (loadWord (header+4)+5*loadWord (header+5)).small R s.mem :=
    ⟨⟨(by unfold header;omega : header+4 < R),.inr (by simp only [Expr.eval];decide),by
      change s.mem (header+4)<R;rw [h.directory];omega⟩,
      (by omega : 5 < R),⟨(by unfold header;omega : header+5<R),.inr (by simp only [Expr.eval];decide),by
        change s.mem (header+5)<R;rw [h.length];omega⟩⟩
  have value : (loadWord terminal).small R s.mem :=
    ⟨(by unfold terminal header;omega : terminal < R),.inr (by simp only [Expr.eval];decide),tagFit⟩
  refine ⟨s.put (tag D H) (s.mem terminal),?_,
    ⟨by unfold tag;omega,high,one,?_,names⟩,put_tag,rfl,rfl,fun i ne => Function.update_of_ne ne _ _⟩
  · rw [←addr]
    exact .store size (.inr (by rw [addr];unfold tag;omega)) value
  · simp only [NatState.put,Function.update_self]
    exact h.code.trans (code_eq _ _)

end DynApproxIdx.Main.StringDrivers.Repair

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace DynApproxIdx.Main.StringDrivers.Repair
open NativeLiteralSliceEqual (Names Terminal topTag)
open RangeTree.RAM

variable {F B D H R q U top last raw : ℕ} {s t : NatState}
  {name : ParseSymbol → ℕ} {inv : ℕ → ParseSymbol} {ops : List FragmentPass} {a : List ℕ}

theorem Walk.payload (h : Walk D H R q U name inv 0 top last ops (a.map ParseSymbol.letter) s t)
    (low : 160 ≤ D) (high : tag D H < q) (lim : q ≤ R) (floor : F ≤ D)
    (one : (finish ops (a.map ParseSymbol.letter)).length ≤ 1)
    (names : Names R name inv (finish ops (a.map ParseSymbol.letter)))
    (hdr : Header D H name (finish ops (a.map ParseSymbol.letter)) t)
    (buf : Buffer F q B raw a t.mem) (sep : raw+a.length < tag D H ∨ tag D H < raw) :
    ∃ u, BEval R sealTag t 1 u ∧ Payload F R H q B ops name inv u.mem (descriptor raw D H) a ∧
      u.input=t.input ∧ u.output=t.output ∧ ∀ i, i ≠ tag D H → u.mem i=t.mem i := by
  obtain ⟨u,ev,term,fr,inp,out,keep⟩ := seal_eval (U:=U) (top:=last) (j:=0+ops.length)
    low high lim one names hdr
  have col := h.toShelf fr (by unfold tag;omega) term
  refine ⟨u,ev,⟨buf.size,buf.start,buf.stop,?_,?_,high,?_⟩,inp,out,keep⟩
  · intro i hi
    exact (keep (raw+i) (by omega)).trans (buf.data _ hi)
  · change D < q;unfold tag at high;omega
  · simpa only [descriptor,Nat.mul_zero,Nat.add_zero] using col.lower floor

end DynApproxIdx.Main.StringDrivers.Repair

open DynApproxIdx.Main.StringDrivers.Repair

theorem solution : DynApproxIdx.Main.StringDrivers.Repair.RepairSpec := by
  refine ⟨seal_room,?_⟩
  intro F B D H R q U top last raw s t name inv ops a h
  exact ⟨by simpa only [Nat.zero_add] using h.bound (Nat.zero_le _),h.frame.grow,h.payload⟩
