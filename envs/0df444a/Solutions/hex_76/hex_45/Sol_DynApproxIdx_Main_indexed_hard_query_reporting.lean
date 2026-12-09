-- Prove2me | solution 1 for DynApproxIdx.Main.indexed_hard_query_reporting
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T18:31:01.779826+00:00
-- url     : https://prove2.me/submissions/c96da62e-3090-46d5-ada2-478e3a34857f

import Definitions.hex_b1.hex_d9.Def_DynApproxIdx_Main_IndexedStartReporting
import Theorems.hex_f0.hex_89.Thm_DynApproxIdx_Main_indexed_seed_interval_reporting
import Theorems.hex_62.hex_79.Thm_DynApproxIdx_Main_persistent_substring_edge_index

open DynApproxIdx.Main PMEdits.Main DynApproxIdx.Main.AnchorRect DynApproxIdx.Main.ReportingIntervals
open DynApproxIdx.Main.IndexedFragmentKeys DynApproxIdx.Main.NamedFragmentLCE
open DynApproxIdx.Main.IndexedAnchorRows DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.IndexedStartReporting

private theorem prefix_path (ops : List FragmentPass) (s : List ParseSymbol) (atLevel : ℕ→List ParseSymbol)
    (base : ℕ) (aligned : ∀ i≤ops.length, atLevel (base+i)=topLayer s (ops.take i)) :
    CompressionPath atLevel base ops := by
  induction ops generalizing s base with
  | nil => trivial
  | cons f fs ih =>
    have zero := aligned 0 (by simp)
    have one := aligned 1 (by simp)
    simp only [Nat.add_zero,List.take_zero,topLayer] at zero
    refine ⟨?_,?_⟩
    · simpa only [List.take_succ_cons,List.take_zero,topLayer,←zero] using one
    · apply ih (f.apply s) (base+1)
      intro i valid
      have eq:=aligned (i+1) (by simp;omega)
      simpa only [List.take_succ_cons,topLayer,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using eq

private theorem bounded_bisect (limit : ℕ) (p q : ℕ→ℕ→Bool)
    (eq : ∀ lo hi,lo≤hi → hi≤limit → p lo hi=q lo hi)
    (fuel lo width : ℕ) (bound : lo+width≤limit+1) :
    bisect p fuel lo width=bisect q fuel lo width := by
  induction fuel generalizing lo width with
  | zero =>
    by_cases empty : width=0
    · simp [bisect,empty]
    · have h:=eq lo (lo+(width-1)) (by omega) (by omega)
      simp [bisect,empty,h]
  | succ f ih =>
    by_cases empty : width=0
    · simp [bisect,empty]
    · have h:=eq lo (lo+(width-1)) (by omega) (by omega)
      have left:=ih lo (width/2) (by omega)
      have right:=ih (lo+width/2) (width-width/2) (by omega)
      rw [bisect,bisect,if_neg empty,if_neg empty,h]
      simp only [left,right]

theorem solution (P : List ℕ) (k : ℕ) (ops : List FragmentPass)
    (layer : ℕ → List ParseSymbol) (hk : 0<k) (hm : k<P.length)
    (path : CompressionPath layer 0 ops) (base : layer 0=P.map ParseSymbol.letter)
    (finished : (layer ops.length).length ≤ 1) (w : ℕ)
    (width : 6*Nat.clog 2 (P.length+max 1 ops.length+3) ≤ w) (ω : ℕ → BitVec w) (κ : QKind) :
    let lam:=max 1 ops.length
    let cap:=5*k*lam
    let beta:=(cap+k)*(2*ops.length+1)+k
    let alpha:=beta+13*k+2
    let reach:=cap*(2*ops.length+1)+2*beta
    ∃ (steps : ℕ) (qs I : List (ℕ × ℕ)) (v : ℕ),
      PatternRun P k ops layer alpha ω steps qs I v ∧
      ∀ (T : List ℕ) (TL : ℕ → List ParseSymbol), CompressionPath TL 0 ops →
        TL 0=T.map ParseSymbol.letter → (TL ops.length).length ≤ 1 →
        ∀ (names : List ParseSymbol), (∀ s∈symbols (build (P.map ParseSymbol.letter) ops), s∈names) →
          (∀ s∈symbols (build (T.map ParseSymbol.letter) ops), s∈names) →
        let p:=layer v
        let globalTrace:=AnchorRect.trace κ k v P T p (TL v) alpha reach
        let keys:=seedArray globalTrace
        let cuts:=splitWords p alpha
        let A:=encode names (build (P.map ParseSymbol.letter) ops)
        let B:=encode names (build (T.map ParseSymbol.letter) ops)
        let letters:=T.map ParseSymbol.letter
        let rounds:=ops.take v
        let top:=topLayer letters rounds
        let rows:=(build letters rounds).rows
        let runRow:=makeRow .runs top
        ∀ (tree : RowSeq) (widthOf : ParseSymbol→ℕ), Sound operations tree →
          flatten tree=(parseRuns top).map packed → (∀ x,widthOf x=x.spell.length) →
          (∀ lo hi, lo≤hi → hi≤T.length →
            (topLayer (layerSlice letters lo (min T.length (hi+(P.length-k)))) ops).length≤1) →
          let test:=interval κ A B P.length T.length keys cuts tree rows runRow rounds widthOf alpha reach k
          let output:=bisect test (Nat.clog 2 (T.length+1)) 0 (T.length+1)
          (∀ lo hi,lo≤hi → hi≤T.length → (test lo hi=true ↔ ∃ x∈queryPositions k P T κ,lo≤x ∧ x≤hi)) ∧
          output.1.Nodup ∧ (∀ x,x∈output.1 ↔ x∈queryPositions k P T κ) ∧
          output.2≤1+2*Nat.clog 2 (T.length+1)*output.1.length := by
  let lam:=max 1 ops.length
  let cap:=5*k*lam
  let beta:=(cap+k)*(2*ops.length+1)+k
  let alpha:=beta+13*k+2
  let reach:=cap*(2*ops.length+1)+2*beta
  obtain ⟨steps,qs,I,v,run,report⟩ := indexed_seed_interval_reporting P k ops layer hk hm path base finished w width ω κ
  refine ⟨steps,qs,I,v,run,?_⟩
  have bounded : v≤ops.length := run.2.2.2.2.2.2.1
  intro T TL tp t0 tf names cnP cnT
  dsimp only
  intro tree widthOf sound numeric widths done
  let letters:=T.map ParseSymbol.letter
  let passes:=ops.take v
  let A:=encode names (build (P.map ParseSymbol.letter) ops)
  let B:=encode names (build letters ops)
  let keys:=seedArray (AnchorRect.trace κ k v P T (layer v) (TL v) alpha reach)
  let cuts:=splitWords (layer v) alpha
  let top:=topLayer letters passes
  let rows:=(build letters passes).rows
  let runRow:=makeRow .runs top
  let e:=fun hi=>min T.length (hi+(P.length-k))
  let part:=fun lo hi=>layerSlice letters lo (e hi)
  let pieces:=fun lo hi i=>topLayer (part lo hi) (ops.take i)
  have contract (lo hi : ℕ) (low : lo≤hi) (high : hi≤T.length) :
      CompressionPath (pieces lo hi) 0 ops ∧ pieces lo hi 0=(frag T lo (e hi)).map ParseSymbol.letter ∧
      (pieces lo hi ops.length).length≤1 := by
    refine ⟨prefix_path ops (part lo hi) (pieces lo hi) 0 (fun i _ => by simp [pieces]),?_,?_⟩
    · simp [pieces,part,layerSlice,frag,letters,topLayer]
    · simpa [pieces] using done lo hi low high
  let fast:=interval κ A B P.length T.length keys cuts tree rows runRow passes widthOf alpha reach k
  let original:=fun lo hi=>ReportingIntervals.check κ A B P.length T.length keys cuts (pieces lo hi v) v alpha reach k lo hi
  have same (lo hi : ℕ) (low : lo≤hi) (high : hi≤T.length) : fast lo hi=original lo hi := by
    have order : lo≤e hi := by dsimp [e];omega
    have endbound : e hi≤letters.length := by simp [e,letters]
    have sizes : passes.length=v := by simp [passes,Nat.min_eq_left bounded]
    have edge:= (persistent_substring_edge_index letters passes lo (e hi) alpha reach order endbound tree widthOf sound numeric widths).1
    change checkEdges κ A B P.length T.length keys cuts (SubstringAnchorIndex.edgeQuery tree rows runRow passes widthOf lo (e hi) alpha reach).1 k lo hi=_
    rw [edge,sizes]
    rfl
  have checked:=report T TL tp t0 tf names cnP cnT
  have verified:=checked.2 pieces contract
  have out:=bounded_bisect T.length fast original same (Nat.clog 2 (T.length+1)) 0 (T.length+1) (by omega)
  change (∀ lo hi,lo≤hi → hi≤T.length → (fast lo hi=true ↔ _)) ∧
    (bisect fast _ _ _).1.Nodup ∧ (∀ x,x∈(bisect fast _ _ _).1 ↔ _) ∧
      (bisect fast _ _ _).2≤1+2*Nat.clog 2 (T.length+1)*(bisect fast _ _ _).1.length
  rw [out]
  refine ⟨?_,verified⟩
  intro lo hi low high
  obtain ⟨pathAt,baseAt,topAt⟩:=contract lo hi low high
  rw [same lo hi low high]
  exact (checked.1 lo hi low high (pieces lo hi) pathAt baseAt topAt).1
