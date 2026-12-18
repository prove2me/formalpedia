-- Prove2me | solution 1 for OptCorrEqEFG.write_qbf_bits
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:30:59.737179+00:00
-- url     : https://prove2.me/submissions/2c31ad2f-e25b-4a51-8756-4fbc4b0e9d75

import Definitions.hex_79.hex_f5.Def_OptCorrEqEFG_QBFFlatData
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_84.hex_af.Thm_Turing_MultiTapeTM_computableInPolyTime_to_tm2

open OptCorrEqEFG OptCorrEqEFG.DNFQBF Turing.MultiTapeTM
namespace OptCorrEqEFG.QBFWriter
abbrev Bits := List Bool
abbrev Raw := ℕ × ℕ × Bits
abbrev GTag := ℕ × ℕ × ℕ
abbrev NTag := ℕ × GTag × Bool × ℕ
abbrev encRaw := encPair encUnary (encPair encUnary encBits)
abbrev encG := encPair encUnary (encPair encUnary encUnary)
abbrev encN := encPair encUnary (encPair encG (encPair encBool encUnary))

private def parse (s : Bits) : Raw :=
  let n := s.idxOf false
  let next := s.drop (n+1)
  let m := next.idxOf false
  (n,m,next.drop (m+1))

private def nvar (x : Raw) := x.1+1
private def nterm (x : Raw) := x.2.1+1
private def universal (x : Raw) (j : ℕ) := decide (j < x.1) && x.2.2.getD j false
private def universals (x : Raw) := (List.range (nvar x)).filter (universal x)
private def rank (x : Raw) (j : ℕ) := ((universals x).filter (fun k => decide (k < j))).length
private def nplayers (x : Raw) := (universals x).length + 3
private def incompatible (x : Raw) (i k : ℕ) (b : Bool) : Bool :=
  if k = x.2.1 then decide (i = x.1) else
  decide (i < x.1) && x.2.2.getD (x.1 + k * (2*x.1+1) + 1 + (if b then 0 else x.1) + i) false

private def gtags (x : Raw) : List GTag :=
  (List.range (nvar x)).map (fun i => (0,0,i)) ++
  (List.range (nvar x)).flatMap fun j => if universal x j then (List.range j).map (fun i => (1,j,i)) ++ [(2,j,j)] else []
private def sa (x : Raw) (g : GTag) := if g.1 = 0 then nterm x else if g.1 = 1 then 2 else 3
private def root : NTag := (0,(0,0,0),false,0)
private def first (g : GTag) : NTag := (1,g,false,0)
private def second (g : GTag) (b : Bool) : NTag := (2,g,b,0)
private def leaf (g : GTag) (b : Bool) (a : ℕ) : NTag := (3,g,b,a)
private def nodes (x : Raw) : List NTag :=
  [root] ++ (gtags x).map first ++
    (gtags x).flatMap (fun g => [second g false,second g true]) ++
    (gtags x).flatMap fun g => [false,true].flatMap fun b =>
      (List.range (sa x g)).map (leaf g b)

private def digits (n : ℕ) : Bits := n.bits.flatMap (fun b => [true,true,false,b])
private def wn (n : ℕ) : Bits := digits n ++ [false,false]
private def wr (neg : Bool) (num den : ℕ) : Bits :=
  [true,true,false,neg] ++ digits num ++ [true,true,true,false] ++ digits den ++ [false,false]
private def wl {α : Type} (f : α → Bits) (l : List α) : Bits := wn l.length ++ l.flatMap f
private def bitNat (b : Bool) : ℕ := if b then 1 else 0
private def zero := wr false 0 1
private def one := wr false 1 1
private def negOne := wr true 1 1
private def acts (x : Raw) (p : ℕ) : List ℕ :=
  if p=0 then List.replicate (nvar x) 2 else if p=1 then [nterm x] else
  ((universals x).find? (fun j => decide (3+rank x j = p))).elim [] (fun j => List.replicate j 2 ++ [3])
private def payoff (x : Raw) (g : GTag) (b : Bool) (a p : ℕ) : Bits :=
  if g.1 = 0 then (if p=2 && !(incompatible x g.2.2 a b) then one else zero)
  else if g.1 = 1 then (if p=2 && a=bitNat b then one else zero)
  else if a=2 then (if p=2 then one else zero)
  else if p=3+rank x g.2.1 then (if a=bitNat b then one else negOne) else zero
private def player (p I : ℕ) := wn 2 ++ wn p ++ wn I
local instance tagBEq : BEq NTag := instBEqOfDecidableEq
private def action (x : Raw) (parent : NTag) (a : ℕ) := wn 2 ++ wn ((nodes x).idxOf parent) ++ wn a
private def row (x : Raw) (v : NTag) : Bits :=
  let g := v.2.1
  let b := v.2.2.1
  let a := v.2.2.2
  if v.1=0 then wn 1 ++ wn 0
  else if v.1=1 then player 0 g.2.2 ++ (wn 1 ++ wn 0 ++ wr false 1 (gtags x).length)
  else if v.1=2 then
    (if g.1=0 then player 1 0 else player (3+rank x g.2.1) g.2.2) ++ action x (first g) (bitNat b)
  else (wn 0 ++ wl (payoff x g b a) (List.range (nplayers x))) ++ action x (second g b) a
private def emit (x : Raw) :=
  (wn (nplayers x) ++ wl (fun p => wl wn (acts x p)) (List.range (nplayers x)) ++ wl (row x) (nodes x)) ++
    wl (fun p => if p=2 then one else zero) (List.range (nplayers x)) ++ one

private theorem bits_nat (n : ℕ) : Computability.encodeNat n = n.bits := by
  have hp (p : PosNum) : Computability.encodePosNum p = (p : ℕ).bits := by
    induction p with
    | one => rfl
    | bit1 p ih => simp [Computability.encodePosNum,PosNum.cast_bit1,← two_mul,ih]
    | bit0 p ih => simp [Computability.encodePosNum,PosNum.cast_bit0,← two_mul,ih,(PosNum.to_nat_pos p).ne']
  have h (q : Num) : Computability.encodeNum q = (q : ℕ).bits := by cases q with
    | zero => rfl
    | pos p => exact hp p
  simpa [Computability.encodeNat] using h (n : Num)

private def word (s : List OnlineCRS.Combine.Sym) := s.flatMap EFGData.symBits
private theorem word_app (s t) : word (s++t) = word s ++ word t := List.flatMap_append ..
private theorem digit_eq (l : Bits) : ((l.map OnlineCRS.Combine.bit).flatMap (fun s =>
    [3,s])).flatMap EFGData.symBits = l.flatMap (fun b => [true,true,false,b]) := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [ih,List.flatMap_append,OnlineCRS.Combine.bit,EFGData.symBits]
private theorem word_nat (n : ℕ) : word (FixpReciprocal.fNat n) = wn n := by
  unfold word FixpReciprocal.fNat FixpReciprocal.frame OnlineCRS.Combine.encNat wn digits
  rw [List.flatMap_append,digit_eq,bits_nat];rfl
private theorem word_rat (q : ℚ) :
    word (FixpReciprocal.fRat q) = wr (decide (q.num < 0)) q.num.natAbs q.den := by
  unfold word FixpReciprocal.fRat FixpReciprocal.frame OnlineCRS.Combine.encRat OnlineCRS.Combine.encInt OnlineCRS.Combine.encNat wr digits
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.cons_append,List.nil_append,digit_eq,bits_nat]
  cases h : decide (q.num < 0) <;> simp [OnlineCRS.Combine.bit,EFGData.symBits,List.append_assoc]
private theorem word_list {α : Type} (f : α → List OnlineCRS.Combine.Sym) (l : List α) :
    word (FixpReciprocal.fList f l) = wl (fun a => word (f a)) l := by
  rw [FixpReciprocal.fList,word_app,word_nat,wl];simp [word,List.flatMap_assoc]

open ComputableTidilyInPolyTime
private abbrev PT := @ComputableTidilyInPolyTime
section Machines
variable {γ : Type} {input : γ ↪ Bits}

private theorem idxFalse {s : γ → Bits} (h : ComputableTidilyInPolyTime s input encBits) :
    ComputableTidilyInPolyTime (fun k => (s k).idxOf false) input encUnary :=
  idxOfWithInput (bitsToList.comp h) (const false)

private theorem parse_pt : ComputableTidilyInPolyTime parse encBits encRaw := by
  have hn := idxFalse (id' (encIn := encBits))
  have hd := bitsDropWithInput (id' (encIn := encBits)) (ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hn)
  have hm := idxFalse hd
  exact hn.prod (hm.prod (bitsDropWithInput hd (ComputableTidilyInDegree.unary_succ.computableTidilyInPolyTime.comp hm)))

private theorem concat_bits {α : Type} {ea : α ↪ Bits} {l : γ → List α} {f : γ → α → Bits}
    (hl : ComputableTidilyInPolyTime l input (encList ea))
    (hf : ComputableTidilyInPolyTime (fun p : γ × α => f p.1 p.2) (encPair input ea) encBits) :
    ComputableTidilyInPolyTime (fun k => (l k).flatMap (f k)) input encBits :=
  listToBits.comp (flatMapWithInput hl (bitsToList.comp hf))

@[local fun_prop] private theorem wl_pt {α : Type} {ea : α ↪ Bits} {l : γ → List α} {f : γ → α → Bits}
    (hl : ComputableTidilyInPolyTime l input (encList ea))
    (hf : ComputableTidilyInPolyTime (fun p : γ × α => f p.1 p.2) (encPair input ea) encBits)
    (hw : ComputableTidilyInPolyTime wn encUnary encBits) :
    ComputableTidilyInPolyTime (fun k => wl (f k) (l k)) input encBits :=
  bitsAppend (hw.comp ((length_list ea).comp hl)) (concat_bits hl hf)

private theorem digits_pt : ComputableTidilyInPolyTime digits encUnary encBits := by
  exact concat_bits (bitsToList.comp (natBits.comp unary_to_binary))
    (show ComputableTidilyInPolyTime (fun p : ℕ × Bool => [true,true,false,p.2]) (encPair encUnary encBool) encBits by fun_prop)
private theorem wn_pt : ComputableTidilyInPolyTime wn encUnary encBits :=
  bitsAppend digits_pt (const _)
private theorem wn_comp {f : γ → ℕ} (hf : ComputableTidilyInPolyTime f input encUnary) :
    ComputableTidilyInPolyTime (fun k => wn (f k)) input encBits := wn_pt.comp hf

-- Machine rules
attribute [local fun_prop] wn_comp
@[local fun_prop] private theorem nvar_pt {x : γ → Raw} 
    (hx : ComputableTidilyInPolyTime x input encRaw) :
    ComputableTidilyInPolyTime (fun k => nvar (x k)) input encUnary := by
  unfold nvar
  fun_prop

@[local fun_prop] private theorem nterm_pt {x : γ → Raw} 
    (hx : ComputableTidilyInPolyTime x input encRaw) :
    ComputableTidilyInPolyTime (fun k => nterm (x k)) input encUnary := by
  unfold nterm
  fun_prop

@[local fun_prop] private theorem universal_pt {x : γ → Raw} {j : γ → ℕ} 
    (hx : ComputableTidilyInPolyTime x input encRaw)
    (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun k => universal (x k) (j k)) input encBool := by
  unfold universal
  fun_prop

@[local fun_prop] private theorem universals_pt {x : γ → Raw} 
    (hx : ComputableTidilyInPolyTime x input encRaw) :
    ComputableTidilyInPolyTime (fun k => universals (x k)) input (encList encUnary) := by
  unfold universals
  fun_prop

@[local fun_prop] private theorem nplayers_pt {x : γ → Raw} 
    (hx : ComputableTidilyInPolyTime x input encRaw) :
    ComputableTidilyInPolyTime (fun k => nplayers (x k)) input encUnary := by
  unfold nplayers
  fun_prop

@[local fun_prop] private theorem rank_pt {x : γ → Raw} {j : γ → ℕ} 
    (hx : ComputableTidilyInPolyTime x input encRaw)
    (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun k => rank (x k) (j k)) input encUnary := by
  unfold rank
  fun_prop

@[local fun_prop] private theorem incompatible_pt {x : γ → Raw} {i : γ → ℕ} {a : γ → ℕ} {b : γ → Bool} 
    (hx : ComputableTidilyInPolyTime x input encRaw)
    (hi : ComputableTidilyInPolyTime i input encUnary)
    (ha : ComputableTidilyInPolyTime a input encUnary)
    (hb : ComputableTidilyInPolyTime b input encBool) :
    ComputableTidilyInPolyTime (fun k => incompatible (x k) (i k) (a k) (b k)) input encBool := by
  unfold incompatible
  fun_prop

@[local fun_prop] private theorem gtags_pt {x : γ → Raw} 
    (hx : ComputableTidilyInPolyTime x input encRaw) :
    ComputableTidilyInPolyTime (fun k => gtags (x k)) input (encList encG) := by
  unfold gtags
  fun_prop

@[local fun_prop] private theorem sa_pt {x : γ → Raw} {g : γ → GTag} 
    (hx : ComputableTidilyInPolyTime x input encRaw)
    (hg : ComputableTidilyInPolyTime g input encG) :
    ComputableTidilyInPolyTime (fun k => sa (x k) (g k)) input encUnary := by
  unfold sa
  fun_prop

@[local fun_prop] private theorem first_pt {g : γ → GTag} 
    (hg : ComputableTidilyInPolyTime g input encG) :
    ComputableTidilyInPolyTime (fun k => first (g k)) input encN := by
  unfold first
  fun_prop

@[local fun_prop] private theorem second_pt {g : γ → GTag} {b : γ → Bool} 
    (hg : ComputableTidilyInPolyTime g input encG)
    (hb : ComputableTidilyInPolyTime b input encBool) :
    ComputableTidilyInPolyTime (fun k => second (g k) (b k)) input encN := by
  unfold second
  fun_prop

@[local fun_prop] private theorem leaf_pt {g : γ → GTag} {b : γ → Bool} {a : γ → ℕ} 
    (hg : ComputableTidilyInPolyTime g input encG)
    (hb : ComputableTidilyInPolyTime b input encBool)
    (ha : ComputableTidilyInPolyTime a input encUnary) :
    ComputableTidilyInPolyTime (fun k => leaf (g k) (b k) (a k)) input encN := by
  unfold leaf
  fun_prop

@[local fun_prop] private theorem nodes_pt {x : γ → Raw} 
    (hx : ComputableTidilyInPolyTime x input encRaw) :
    ComputableTidilyInPolyTime (fun k => nodes (x k)) input (encList encN) := by
  unfold nodes
  fun_prop

@[local fun_prop] private theorem wr_pt {b : γ → Bool} {a : γ → ℕ} {j : γ → ℕ} 
    (hb : ComputableTidilyInPolyTime b input encBool)
    (ha : ComputableTidilyInPolyTime a input encUnary)
    (hj : ComputableTidilyInPolyTime j input encUnary) :
    ComputableTidilyInPolyTime (fun k => wr (b k) (a k) (j k)) input encBits := by
  exact bitsAppend (bitsAppend (bitsAppend (bitsAppend (by fun_prop) (digits_pt.comp ha))
    (const [true,true,true,false])) (digits_pt.comp hj)) (const [false,false])

@[local fun_prop] private theorem bitNat_pt {b : γ → Bool} 
    (hb : ComputableTidilyInPolyTime b input encBool) :
    ComputableTidilyInPolyTime (fun k => bitNat (b k)) input encUnary := by
  unfold bitNat
  fun_prop

@[local fun_prop] private theorem acts_pt {x : γ → Raw} {p : γ → ℕ} 
    (hx : ComputableTidilyInPolyTime x input encRaw)
    (hp : ComputableTidilyInPolyTime p input encUnary) :
    ComputableTidilyInPolyTime (fun k => acts (x k) (p k)) input (encList encUnary) := by
  have hh : ComputableTidilyInPolyTime (fun k => (universals (x k)).find?
      (fun j => decide (3+rank (x k) j = p k))) input (encOption encUnary) := by
    refine findWithInput (universals_pt hx) ?_
    apply decide_eq' (encB := encUnary) <;> fun_prop
  have tail := optionElimWithInput (body := fun (_ : γ) j => List.replicate j 2 ++ [3])
    (encC := encList encUnary) hh (const []) (by fun_prop)
  unfold acts
  apply ite_decide
  · exact decide_eq' (encB := encUnary) hp (const 0)
  · fun_prop
  · apply ite_decide
    · exact decide_eq' (encB := encUnary) hp (const 1)
    · fun_prop
    · exact tail

@[local fun_prop] private theorem payoff_pt {x : γ → Raw} {g : γ → GTag} {b : γ → Bool} {a : γ → ℕ} {p : γ → ℕ} 
    (hx : ComputableTidilyInPolyTime x input encRaw)
    (hg : ComputableTidilyInPolyTime g input encG)
    (hb : ComputableTidilyInPolyTime b input encBool)
    (ha : ComputableTidilyInPolyTime a input encUnary)
    (hp : ComputableTidilyInPolyTime p input encUnary) :
    ComputableTidilyInPolyTime (fun k => payoff (x k) (g k) (b k) (a k) (p k)) input encBits := by
  unfold payoff
  fun_prop

@[local fun_prop] private theorem player_pt {a : γ → ℕ} {i : γ → ℕ} 
    (ha : ComputableTidilyInPolyTime a input encUnary)
    (hi : ComputableTidilyInPolyTime i input encUnary) :
    ComputableTidilyInPolyTime (fun k => player (a k) (i k)) input encBits := by
  unfold player
  fun_prop

@[local fun_prop] private theorem action_pt {x : γ → Raw} {v : γ → NTag} {a : γ → ℕ} 
    (hx : ComputableTidilyInPolyTime x input encRaw)
    (hv : ComputableTidilyInPolyTime v input encN)
    (ha : ComputableTidilyInPolyTime a input encUnary) :
    ComputableTidilyInPolyTime (fun k => action (x k) (v k) (a k)) input encBits := by
  exact bitsAppend (bitsAppend (const _) (wn_pt.comp (idxOfWithInput (nodes_pt hx) hv))) (wn_pt.comp ha)

@[local fun_prop] private theorem row_pt {x : γ → Raw} {v : γ → NTag} 
    (hx : ComputableTidilyInPolyTime x input encRaw)
    (hv : ComputableTidilyInPolyTime v input encN) :
    ComputableTidilyInPolyTime (fun k => row (x k) (v k)) input encBits := by
  have hw := wn_pt
  unfold row
  fun_prop

@[local fun_prop] private theorem emit_pt {x : γ → Raw} 
    (hx : ComputableTidilyInPolyTime x input encRaw) :
    ComputableTidilyInPolyTime (fun k => emit (x k)) input encBits := by
  have hw := wn_pt
  unfold emit
  fun_prop

end Machines

private structure Spec (x : Raw) (Φ : DNFQBF) : Prop where
  hn : nvar x = Φ.n
  hm : nterm x = Φ.m
  hu : ∀ j : Fin Φ.n, universal x j.val = Φ.univ j
  hc : ∀ (i : Fin Φ.n) (k : Fin Φ.m) (b : Bool), incompatible x i.val k.val b =
      decide ((i,!b) ∈ Φ.term k)

open Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance nodeBEq {Φ : DNFQBF} : BEq Φ.Node :=
  @instBEqOfDecidableEq Φ.Node (fun a b => Classical.propDecidable (a=b))
private def gd {Φ : DNFQBF} (g : Φ.Gad) : GTag :=
  match g.val with
  | .compat i => (0,0,i.val)
  | .know j i => (1,j.val,i.val)
  | .doubt j => (2,j.val,j.val)
private def nd {Φ : DNFQBF} : Φ.Node → NTag
  | .inl _ => root
  | .inr (.inl g) => first (gd g)
  | .inr (.inr (.inl (g,b))) => second (gd g) b
  | .inr (.inr (.inr ⟨g,b,a⟩)) => leaf (gd g) b a.val

private theorem g_inj {Φ : DNFQBF} : Function.Injective (@gd Φ) := by
  rintro ⟨g,h⟩ ⟨k,u⟩ he
  cases g <;> cases k <;> simp_all [gd,Fin.ext_iff]

private theorem n_inj {Φ : DNFQBF} : Function.Injective (@nd Φ) := by
  rintro (z|g|⟨g,b⟩|⟨g,b,a⟩) (w|k|⟨k,c⟩|⟨k,c,t⟩) he <;>
    simp [nd,root,first,second,leaf,g_inj.eq_iff] at he ⊢
  all_goals grind [Fin.ext_iff]

private theorem g_list {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) :
    gtags x = Φ.gadgetList.map gd := by
  unfold gtags gadgetList
  rw [h.hn, ← List.map_coe_finRange_eq_range,List.map_map,List.flatMap_map]
  simp only [List.map_append,List.map_map,List.map_flatMap]
  congr 1
  apply List.flatMap_congr;intro j hj
  rw [h.hu]
  by_cases he : Φ.univ j = true
  · simp [he,← List.map_coe_finRange_eq_range,List.map_map,gd,Function.comp_def]
  · simp [he]

private theorem sec_acts {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) (g : Φ.Gad) :
    sa x (gd g) = Φ.secActs g.val := by
  rcases g with ⟨g,hg⟩;cases g <;> simp [sa,gd,secActs,h.hm]

private theorem n_list {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) :
    nodes x = Φ.nodeList.map nd := by
  unfold nodes nodeList
  simp only [g_list h,List.map_append,List.map_map,List.flatMap_map,List.map_cons,List.map_nil]
  congr 1
  · congr 1
    congr 1
    simp only [SProd.sprod,List.product,List.map_flatMap]
    apply List.flatMap_congr;intros;rfl
  · rw [List.sigma,List.map_flatMap]
    apply List.flatMap_congr;intro g hg
    simp [sec_acts h,List.product,List.map_flatMap,← List.map_coe_finRange_eq_range,List.map_map,nd,leaf,Function.comp_def]

private theorem idx_map {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (hf : Function.Injective f)
    (l : List α) (a : α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons b l ih => by_cases h : a=b <;> first | subst b;simp | simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr (Ne.symm h),beq_eq_false_iff_ne.mpr (fun e => (Ne.symm h) (hf e)),ih]

private theorem count_fin {n : ℕ} (f : Fin n → Bool) :
    ((List.finRange n).filter f).length = (Finset.univ.filter fun j => f j = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1;ext a;simp

private theorem us_list {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) :
    universals x = ((List.finRange Φ.n).filter Φ.univ).map Fin.val := by
  simp [universals,h.hn,← List.map_coe_finRange_eq_range,List.filter_map,h.hu,Function.comp_def]
private theorem num_p {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) :
    nplayers x = Φ.numUniv + 3 := by simp [nplayers,us_list h,numUniv,count_fin]
private theorem rank_eq {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) (j : Fin Φ.n) :
    rank x j.val = Φ.univRank j := by
  simp only [rank,us_list h,List.filter_map,List.length_map,List.filter_filter,univRank]
  rw [count_fin];congr 1;ext k;simp [Function.comp_def,and_comm]

section
variable (Φ : DNFQBF)
private theorem rank_lt {i j : Fin Φ.n} (hi : Φ.univ i = true) (hlt : i < j) :
    Φ.univRank i < Φ.univRank j := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).2
  · exact ⟨i, by simp [hi,hlt], by simp⟩
  · intro k hk; simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hk ⊢
    exact ⟨hk.1,hk.2.trans hlt⟩
private theorem player_inj {i j : Fin Φ.n} (hi : Φ.univ i = true) (hj : Φ.univ j = true)
    (he : Φ.forallPlayer i hi = Φ.forallPlayer j hj) : i = j := by
  have := congrArg Fin.val he
  simp only [forallPlayer,Nat.add_right_inj] at this
  rcases lt_trichotomy i j with h|h|h
  · exact ((rank_lt Φ hi h).ne this).elim
  · exact h
  · exact ((rank_lt Φ hj h).ne this.symm).elim
private theorem ua (j : Fin Φ.n) (hj : Φ.univ j = true) :
    Φ.gameActs (Φ.forallPlayer j hj) = List.replicate j.val 2 ++ [3] := by
  have h : ∃ t : Fin Φ.n, ∃ ht : Φ.univ t = true, Φ.forallPlayer t ht = Φ.forallPlayer j hj := ⟨j,hj,rfl⟩
  obtain ⟨hh,hp⟩ := Classical.choose_spec h
  have eq := player_inj Φ hh hj hp
  have hn0 : (Φ.forallPlayer j hj).val ≠ 0 := by dsimp [forallPlayer];omega
  have hn1 : (Φ.forallPlayer j hj).val ≠ 1 := by dsimp [forallPlayer];omega
  simp only [gameActs,if_neg hn0,if_neg hn1,dif_pos h,eq]

private theorem mem_gads (g : Φ.Gad) : g ∈ Φ.gadgetList := by
  classical
  unfold gadgetList
  rcases g with ⟨g,hg⟩
  cases g with
  | compat i => apply List.mem_append_left;exact List.mem_map_of_mem (List.mem_finRange i)
  | know j i =>
    apply List.mem_append_right;apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_finRange _,?_⟩
    simp only [dif_pos hg.1];apply List.mem_append_left
    exact List.mem_map.mpr ⟨⟨i.val,hg.2⟩,List.mem_finRange _,rfl⟩
  | doubt j =>
    apply List.mem_append_right;apply List.mem_flatMap.mpr
    change Φ.univ j = true at hg
    exact ⟨j,List.mem_finRange _,by simp [hg]⟩

private theorem nodup_gads : Φ.gadgetList.Nodup := by
  classical
  unfold gadgetList;rw [List.nodup_append]
  refine ⟨List.Nodup.map (fun _ _ he => by simpa using congrArg Subtype.val he) (List.nodup_finRange _),?_,?_⟩
  · apply List.nodup_flatMap.mpr;constructor
    · intro j _;split_ifs
      next hj =>
        rw [List.nodup_append]
        refine ⟨List.Nodup.map (fun i k he => ?_) (List.nodup_finRange _),by simp,?_⟩
        · have hh := congrArg Subtype.val he;simp at hh;apply Fin.ext;exact hh
        · intro u hu v hv
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
          simp only [List.mem_singleton] at hv;subst v;intro he;cases he
      next => simp
    · apply (List.nodup_finRange Φ.n).imp
      intro j k hne g hj hk
      dsimp only at hj hk
      split_ifs at hj with h1 <;> try contradiction
      split_ifs at hk with h2 <;> try contradiction
      simp only [List.mem_append,List.mem_map,List.mem_singleton] at hj hk
      rcases hj with ⟨i,_,rfl⟩|rfl <;> rcases hk with ⟨r,_,h⟩|h <;>
        have hh := congrArg Subtype.val h <;> simp_all
  · intro g hg u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hu
    split_ifs at hj with h
    · simp only [List.mem_append,List.mem_map,List.mem_singleton] at hj
      rcases hj with ⟨k,_,rfl⟩|rfl <;> intro he <;> cases he
    · simp at hj


end

private theorem acts_eq {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) (p : Φ.Player) :
    acts x p.val = Φ.gameActs p := by
  classical
  by_cases h0 : p.val=0
  · simp [acts,gameActs,h0,h.hn]
  by_cases h1 : p.val=1
  · simp [acts,gameActs,h0,h1,h.hm]
  simp only [acts,if_neg h0,if_neg h1]
  cases he : (universals x).find? (fun j => decide (3+rank x j=p.val)) with
  | some k =>
    obtain ⟨j,hj,hk⟩ := List.mem_map.mp (us_list h ▸ List.mem_of_find?_eq_some he)
    subst k
    have un := (List.mem_filter.mp hj).2
    have hr := (of_decide_eq_true (List.find?_some (p := fun j => decide (3+rank x j=p.val)) he) : 3+rank x j.val=p.val)
    rw [rank_eq h] at hr
    have ep : Φ.forallPlayer j un = p := Fin.ext hr
    rw [← ep,ua]
    rfl
  | none =>
    have no : ¬ ∃ j : Fin Φ.n, ∃ hj : Φ.univ j = true, Φ.forallPlayer j hj=p := by
      rintro ⟨j,hj,eq⟩
      have hm : j.val ∈ universals x := by rw [us_list h];exact List.mem_map.mpr ⟨j,by simp [hj],rfl⟩
      apply (List.find?_eq_none.mp he j.val hm)
      simp only [decide_eq_true_eq,rank_eq h]
      exact congrArg Fin.val eq
    simp [gameActs,h0,h1,no]

private theorem num_g {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) : (gtags x).length = Fintype.card Φ.Gad := by
  rw [g_list h,List.length_map,← List.toFinset_card_of_nodup (nodup_gads Φ)]
  rw [show Φ.gadgetList.toFinset = Finset.univ by ext g;simp [mem_gads Φ g],Finset.card_univ]

open FixpReciprocal
private theorem pay_eq {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) (g : Φ.Gad) (b : Bool)
    (a : Fin (Φ.secActs g.val)) (p : Φ.Player) :
    payoff x (gd g) b a.val p.val = word (fRat (Φ.leafPay g b a.val p)) := by
  rcases g with ⟨g,hg⟩
  cases g with
  | compat i =>
    have ha : a.val < Φ.m := a.isLt
    have hc := h.hc i ⟨a.val,ha⟩ b
    simp only [gd,payoff,if_pos rfl,leafPay,dif_pos ha,hc]
    split_ifs <;> simp_all [zero,one,word_rat]
  | know j i =>
    simp only [gd,payoff,leafPay];simp [bitNat,litAct]
    split_ifs <;> simp_all [zero,one,word_rat]
  | doubt j =>
    have hr := rank_eq h j
    simp only [gd,payoff,leafPay]
    simp [hr,forallPlayer,bitNat,litAct,Fin.ext_iff]
    split_ifs <;> simp_all [zero,one,negOne,word_rat]

private noncomputable def entry {Φ : DNFQBF} (v : Φ.Node) : FlatKind × Option (ℕ × (ℚ ⊕ ℕ)) :=
  (match Φ.game.kind v with
  | .leaf u => FlatKind.leaf (List.ofFn u)
  | .chance => FlatKind.chance
  | .player i I => FlatKind.player i.val I,
  (Φ.game.inEdge v).map fun (u,l) => (Φ.nodeList.idxOf u,l))

private theorem wl_range {n : ℕ} {α : Type} (f : ℕ → Bits) (g : Fin n → α) (code : α → Bits)
    (he : ∀ j : Fin n, f j.val = code (g j)) :
    wl f (List.range n) = wl code (List.ofFn g) := by
  unfold wl;simp only [List.length_range,List.length_ofFn];congr 1
  rw [← List.map_coe_finRange_eq_range,List.ofFn_eq_map,List.flatMap_map,List.flatMap_map]
  exact List.flatMap_congr fun j _ => he j

private theorem row_eq {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) (v : Φ.Node) :
    row x (nd v) = word (EFGData.encNode (entry v)) := by
  classical
  have hi (z : Φ.Node) : (nodes x).idxOf (nd z) = Φ.nodeList.idxOf z := by
    rw [n_list h]
    exact @idx_map Φ.Node NTag (fun a b => Classical.propDecidable (a=b)) _ nd n_inj Φ.nodeList z
  rcases v with z|g|⟨g,b⟩|⟨g,b,a⟩
  · rfl
  · have hz : Φ.nodeList.idxOf (.inl ()) = 0 := by unfold nodeList;apply List.idxOf_cons_self
    have hn : 0 < Fintype.card Φ.Gad := Fintype.card_pos_iff.mpr ⟨g⟩
    simp only [nd,first,row,entry,game,EFGData.encNode,EFGData.encKind,EFGData.encEdge,Option.map_some,
      word_app,word_nat,word_rat,player,num_g h,one_div,Rat.inv_natCast_num_of_pos hn,Rat.inv_natCast_den_of_pos hn,hz]
    cases g with | mk g hv => cases g <;> rfl
  · have idx := hi (.inr (.inl g))
    change (nodes x).idxOf (first (gd g)) = _ at idx
    simp only [nd,second,row,action,entry,game,EFGData.encNode,EFGData.encEdge,Option.map_some,word_app,word_nat,idx]
    rcases g with ⟨g,hg⟩
    cases g <;> simp [gd,secKind,EFGData.encKind,word_app,word_nat,player,rank_eq h,forallPlayer,litAct,bitNat,
      Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < Φ.numUniv+3)]
  · have idx := hi (.inr (.inr (.inl (g,b))))
    change (nodes x).idxOf (second (gd g) b) = _ at idx
    simp only [nd,leaf,row,action,entry,game,EFGData.encNode,EFGData.encKind,EFGData.encEdge,Option.map_some,
      word_app,word_nat,word_list,idx]
    simp only [show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,if_false]
    rw [num_p h,wl_range _ (Φ.leafPay g b a.val) (fun q => word (fRat q)) (pay_eq h g b a)]

private theorem acts_code {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) (p : Φ.Player) :
    wl wn (acts x p.val) = word (fList fNat (Φ.gameActs p)) := by
  rw [acts_eq h,word_list];simp only [word_nat]

private theorem ob_code {Φ : DNFQBF} (p : Φ.Player) :
    (if p.val=2 then one else zero) = word (fRat (Φ.objΦ p)) := by
  by_cases he : p.val=2
  · rw [if_pos he];change one = word (fRat (if p.val=2 then 1 else 0));rw [if_pos he];rfl
  · rw [if_neg he];change zero = word (fRat (if p.val=2 then 1 else 0));rw [if_neg he];rfl

private theorem nodes_code {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) :
    wl (row x) (nodes x) = wl (fun r => word (EFGData.encNode r)) (Φ.nodeList.map entry) := by
  unfold wl;rw [n_list h,List.length_map,List.length_map,List.flatMap_map,List.flatMap_map]
  exact congrArg (_ ++ ·) (List.flatMap_congr fun v _ => row_eq h v)

private theorem flat_word (Φ : DNFQBF) : Φ.flatThreshold.encBool =
    (wn (Φ.numUniv+3) ++ wl (fun t => word (fList fNat t)) (List.ofFn Φ.gameActs) ++
      wl (fun t => word (EFGData.encNode t)) (Φ.nodeList.map entry)) ++
        wl (fun t => word (fRat t)) (List.ofFn Φ.objΦ) ++ one := by
  have en : Φ.flatThreshold.game.nodes = Φ.nodeList.map entry := by
    unfold flatThreshold EFG.toFlat;apply congrArg₂ List.map _ rfl
    funext v
    apply Prod.ext
    · cases hk : Φ.game.kind v <;> simp [entry,hk]
    · cases hv : Φ.game.inEdge v with
      | none => simp [entry,hv]
      | some e => rcases e with ⟨u,l⟩;simp [entry,hv]
  change word (ThrData.encSym Φ.flatThreshold) = _
  unfold ThrData.encSym EFGData.encData
  rw [en]
  change word ((fNat (Φ.numUniv+3) ++ fList (fList fNat) (List.ofFn Φ.gameActs) ++
     fList EFGData.encNode (Φ.nodeList.map entry)) ++ fList fRat (List.ofFn Φ.objΦ) ++ fRat 1) = _
  rw [word_app,word_app,word_app,word_app,word_nat,word_list,word_list,word_list]
  rfl

private theorem emission_eq {x : Raw} {Φ : DNFQBF} (h : Spec x Φ) :
    emit x = Φ.flatThreshold.encBool := by
  have ac := wl_range (fun p => wl wn (acts x p)) Φ.gameActs (fun t => word (fList fNat t)) (acts_code h)
  have ob := wl_range (fun p => if p=2 then one else zero) Φ.objΦ (fun t => word (fRat t)) ob_code
  unfold emit;rw [num_p h,ac,ob,nodes_code h,flat_word]

private def rawOf (q : QBFBackdoor.CNFInst) : Raw :=
  (q.n,q.m,List.ofFn q.φ.q ++ QBFBackdoor.encList QBFBackdoor.encClause (List.ofFn q.φ.clause))
private theorem unary_prefix (n : ℕ) (s : Bits) :
    (List.replicate n true ++ false :: s).idxOf false = n ∧
    (List.replicate n true ++ false :: s).drop (n+1) = s := by
  induction n with
  | zero => simp [List.idxOf_cons]
  | succ n ih => simp [List.replicate_succ,List.idxOf_cons,ih]

private theorem parse_eq (q : QBFBackdoor.CNFInst) :
    parse (QBFBackdoor.encCNF q) = rawOf q := by
  unfold parse rawOf QBFBackdoor.encCNF QBFBackdoor.encNat
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [(unary_prefix _ _).1,(unary_prefix _ _).2,(unary_prefix _ _).1,(unary_prefix _ _).2]

private theorem cons_matrix {n : ℕ} (l : List (Finset (Fin n × Bool))) (k : Fin l.length)
    (i : Fin n) (b : Bool) :
    (QBFBackdoor.encList QBFBackdoor.encClause l).getD
       (k.val * (2*n+1)+1+(if b then 0 else n)+i.val) false = decide ((i,b) ∈ l.get k) := by
  induction l with
  | nil => exact Fin.elim0 k
  | cons c l ih =>
    let row := QBFBackdoor.encClause c
    have hr : row.length = 2*n := by simp [row,QBFBackdoor.encClause,two_mul]
    have he : QBFBackdoor.encList QBFBackdoor.encClause (c::l) = true::(row ++ QBFBackdoor.encList QBFBackdoor.encClause l) := by simp [QBFBackdoor.encList,row]
    rw [he]
    refine Fin.cases ?_ (fun j => ?_) k
    · have bound : n+i.val < 2*n := by omega
      cases b
      · change (true :: (row ++ _)).getD (0*(2*n+1)+1+n+i.val) false = _
        rw [show 0*(2*n+1)+1+n+i.val = (n+i.val)+1 by omega]
        simp [row,QBFBackdoor.encClause,List.getD_eq_getElem?_getD,List.getElem?_append,hr,bound,i.isLt] <;> rfl
      · change (true :: (row ++ _)).getD (0*(2*n+1)+1+0+i.val) false = _
        rw [show 0*(2*n+1)+1+0+i.val = i.val+1 by omega]
        simp [row,QBFBackdoor.encClause,List.getD_eq_getElem?_getD,List.getElem?_append,i.isLt] <;> rfl
    · have hidx : j.succ.val*(2*n+1)+1+(if b then 0 else n)+i.val =
            (row.length + (j.val*(2*n+1)+1+(if b then 0 else n)+i.val))+1 := by
          rw [hr,Fin.val_succ,Nat.add_mul];omega
      rw [hidx];simpa [List.getD_eq_getElem?_getD,List.getElem?_append] using ih j

private theorem raw_spec (q : QBFBackdoor.CNFInst) : Spec (rawOf q) (dualGameFormula q) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · change ∀ j : Fin (q.n+1), universal (rawOf q) j.val = Fin.lastCases false q.φ.q j
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [universal,rawOf]
    · simp [universal,rawOf,i.isLt,List.getD_eq_getElem?_getD,List.getElem?_append]
  · change ∀ (i : Fin (q.n+1)) (k : Fin (q.m+1)) (b : Bool), incompatible (rawOf q) i.val k.val b =
      decide ((i,!b) ∈ (Fin.lastCases (motive := fun _ : Fin (q.m+1) => Finset (Fin (q.n+1) × Bool))
        {(Fin.last q.n,false),(Fin.last q.n,true)} (fun k => (q.φ.clause k).image (fun l => (l.1.castSucc,!l.2))) k))
    intro i k b
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [Fin.lastCases_last]
      cases b <;> simp [incompatible,rawOf,Fin.ext_iff]
    · rw [Fin.lastCases_castSucc]
      refine Fin.lastCases ?_ (fun u => ?_) i
      · simp [incompatible,rawOf,j.isLt.ne,Finset.mem_image,Fin.ext_iff];intro z _;exact z.isLt.ne
      · have mat := cons_matrix (List.ofFn q.φ.clause) ⟨j.val,by simpa using j.isLt⟩ u b
        simp only [List.get_eq_getElem,List.getElem_ofFn] at mat
        unfold incompatible rawOf
        simp only [Fin.val_castSucc,if_neg j.isLt.ne,decide_eq_true u.isLt,Bool.true_and]
        rw [List.getD_append_right _ _ _ _ (by simp;omega),List.length_ofFn]
        have off : q.n + ↑j*(2*q.n+1)+1+(if b then 0 else q.n)+u.val - q.n =
            ↑j*(2*q.n+1)+1+(if b then 0 else q.n)+u.val := by omega
        rw [off,mat]
        simp [Finset.mem_image,Prod.ext_iff,Fin.ext_iff];constructor
        · intro H;exact ⟨u,H,rfl⟩
        · rintro ⟨a,ha,eq⟩;exact (Fin.ext eq : a=u) ▸ ha
end

end OptCorrEqEFG.QBFWriter

open OptCorrEqEFG.QBFWriter in
theorem solution :
    Nonempty (Turing.TM2ComputableInPolyTime QBFBackdoor.encCNF (fun t : OptCorrEqEFG.ThrData => t.encBool)
      (fun x => (OptCorrEqEFG.dualGameFormula x).flatThreshold)) := by
  have pt : ComputableTidilyInPolyTime (fun b => emit (parse b)) encBits encBits := emit_pt parse_pt
  obtain ⟨m⟩ := computableInPolyTime_to_tm2 (computableInPolyTime_iff_computableTidilyInPolyTime.mpr pt)
  refine ⟨{m with outputsFun := fun x => ?_}⟩
  have h := m.outputsFun (QBFBackdoor.encCNF x)
  change Turing.TM2OutputsInTime m.tm _ (some ((emit (parse (QBFBackdoor.encCNF x))).map _)) _ at h
  rwa [parse_eq,emission_eq (raw_spec x)] at h
