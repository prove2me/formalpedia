-- Prove2me | solution 1 for ssc_d1_protected_input
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:50.446485+00:00
-- url     : https://prove2.me/submissions/e277d44a-0909-4df7-84d4-003a05d6456c

import Definitions.hex_5a.hex_d0.Def_SscSpreadTape
import Theorems.hex_2d.hex_48.Thm_ssc_tm_spread_input
import Theorems.hex_47.hex_82.Thm_ssc_d1_track_vertex
import Theorems.hex_ec.hex_38.Thm_ssc_tm_filled_agreement
import Theorems.hex_c1.hex_15.Thm_ssc_tm_sequence
import Theorems.hex_e7.hex_2a.Thm_ssc_d1_query_format
import Mathlib.Tactic.Ring
open Ssc Ssc.D1

private theorem widen {q t : ℕ} {M : Machine q} {lo hi lo' hi' : ℤ} {x y}
    (run : Segment M lo hi x t y) (low : lo'≤lo) (high : hi≤hi') : Segment M lo' hi' x t y := by
  induction run with
  | stop z bound => exact .stop z ⟨low.trans bound.1,bound.2.trans high⟩
  | cons bound step _ ih => exact .cons ⟨low.trans bound.1,bound.2.trans high⟩ step ih

theorem solution {q : ℕ} (M : Ssc.Machine q) (A b : ℕ) (I : Ssc.D1.Input) (entry : Ssc.D1.Entry I)
    (positive : 0<I.s) (evaluation : Ssc.D1.Evaluates M A b I entry) (v : Ssc.D1.Vertex I)
    (args : List Bool) (arity : args.length=(Ssc.D1.ports I v).length) :
    let word := Ssc.D1.query I v args
    let n := word.length
    let N := I.s+(Ssc.D1.encode I).length+2
    let space := N^b
    let base : ℤ := 1-(n:ℤ)
    let lo := min (-(n:ℤ)-1) (base-2*space)
    let hi := max ((n:ℤ)+1) (base+2*((space:ℤ)+I.ell*I.prec))
    let code := Ssc.sequenceTM Ssc.spreadMachine (Ssc.trackMachine M)
    ∃ (steps : ℕ) (finish : Ssc.Cfg (159+(Ssc.trackStates q+1)) × ℤ),
      Ssc.Segment code lo hi (Turing.TM0.init word,0) steps finish ∧
      Turing.TM0.step code finish.1=none ∧ Ssc.trackOutputAt finish.1 (Ssc.D1.record I (entry v args)) ∧
      (steps:ℝ)≤3*(n:ℝ)*((n:ℝ)+1)+2*(n:ℝ)+4+
        2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ))) ∧
      ∀ j : ℤ, Ssc.cell finish (-(n:ℤ)+2*j)=Ssc.cell ((Turing.TM0.init word : Ssc.Cfg q),0) j := by
  let word := Ssc.D1.query I v args
  let n := word.length
  let base : ℤ := 1-(n:ℤ)
  let N := I.s+(Ssc.D1.encode I).length+2
  let S := N^b
  let len := I.ell*I.prec
  let src : Cfg q × ℤ := (Turing.TM0.init word,0)
  let start : Cfg (trackStates q) × ℤ := (⟨trackLive 0,filledTape word⟩,base)
  obtain ⟨initial,saved⟩ := ssc_tm_filled_agreement word q (-(S:ℤ)) ((S:ℤ)+len)
  have prepared : OnTrack base (-(S:ℤ)) ((S:ℤ)+len) src start := by
    refine ⟨rfl,by simp [start,src],?_⟩
    intro j l h
    have eq := initial.2.2 j l h
    change (filledTape word).nth (1+2*j-1)=_ at eq
    change (filledTape word).nth (base+2*j-base)=_
    rwa [show base+2*j-base=1+2*j-1 by ring]
  have keep0 (j : ℤ) : cell start (-(n:ℤ)+2*j)=cell src j := by
    have eq := saved j
    change (filledTape word).nth (2*j-1)=_ at eq
    change (filledTape word).nth (-(n:ℤ)+2*j-base)=_
    rwa [show -(n:ℤ)+2*j-base=2*j-1 by dsimp [base]; ring]
  obtain ⟨u,endSim,sim,stops,out,amount,stable⟩ := ssc_d1_track_vertex M A b I entry evaluation v args arity base start prepared
  obtain ⟨prep,prepHalt⟩ := ssc_tm_spread_input word (ssc_d1_query_format I v args positive).1
  have pre := widen prep (min_le_left _ (base-2*(S:ℤ))) (le_max_left _ (base+2*((S:ℤ)+len)))
  have second := widen sim (min_le_right (-(n:ℤ)-1) _) (le_max_right ((n:ℤ)+1) _)
  obtain ⟨whole,finishHalt⟩ := ssc_tm_sequence spreadMachine (trackMachine M) pre prepHalt second
  let finish := liftPos (secondLabel 159) endSim
  refine ⟨3*n*(n+1)+2*n+3+1+u,finish,?_,finishHalt stops,out,?_,?_⟩
  · have init : liftPos (firstLabel (trackStates q)) ((Turing.TM0.init word : Cfg 159),0)=
        ((Turing.TM0.init word : Cfg (159+(trackStates q+1))),0) := rfl
    rw [init] at whole
    exact whole
  · change (u:ℝ)≤2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ))) at amount
    change ((3*n*(n+1)+2*n+3+1+u:ℕ):ℝ)≤3*(n:ℝ)*((n:ℝ)+1)+2*(n:ℝ)+4+
      2*((N:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)))
    push_cast
    linarith only [amount]
  · intro j
    have keep := stable (j-1)
    rw [show base+2*(j-1)+1=-(n:ℤ)+2*j by dsimp [base]; ring] at keep
    exact keep.trans (keep0 j)
