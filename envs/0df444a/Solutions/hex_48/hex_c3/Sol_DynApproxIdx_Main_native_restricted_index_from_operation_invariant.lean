-- Prove2me | solution 1 for DynApproxIdx.Main.native_restricted_index_from_operation_invariant
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:50:12.07246+00:00
-- url     : https://prove2.me/submissions/14748ee1-e8e2-41cd-b506-cd55f34fb79f

import Definitions.hex_15.hex_d1.Def_DynApproxIdx_Main_NativeRestrictedTrace

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRestrictedTrace
open MeasureTheory
set_option maxHeartbeats 1500000

private theorem fromAppend {w : ℕ} (R : Program) (ω : ℕ→BitVec w) (xs : List (List ℕ)) (x : List ℕ)
    (c : Option (Config w)) :
    stateFrom R ω c (xs++[x])=(stateFrom R ω c xs).bind (fun d=>complete R ω (feed d x)) := by
  induction xs generalizing c with
  | nil =>
    cases c with
    | none => rfl
    | some c => cases h : complete R ω (feed c x) <;> simp [stateFrom,h]
  | cons y ys ih =>
    cases c with
    | none => rfl
    | some c => exact ih (complete R ω (feed c y))

private theorem stateNext {w : ℕ} (R : Program) (ω : ℕ→BitVec w) (inp : List ℕ) (ops : List (List ℕ))
    (i : ℕ) (op : List ℕ) (c : Config w)
    (operation : ops[i]?=some op) (here_ : stateAt R ω inp ops i=some c) :
    stateAt R ω inp ops (i+1)=complete R ω (feed c op) := by
  have ⟨index,value⟩:=List.getElem?_eq_some_iff.mp operation
  unfold stateAt at here_ ⊢
  rw [List.take_succ_eq_append_getElem index,value,fromAppend,here_]
  rfl

theorem solution : NativeRestrictedTrace.Spec := by
  intro c e b R K d controls
  refine ⟨controls.1,?_⟩
  intro k hk s σ allowed w width L F S Bound ops
  obtain ⟨good,I,risk,init,step⟩:=controls.2 k hk s σ allowed w width
  have initState (ω : ℕ→BitVec w) : ∃ v,stateAt R ω [k,s] ops 0=some v ∧ I ω 0 v := by
    obtain ⟨time,v,trace,valid,_⟩:=init ω
    refine ⟨v,?_,valid⟩
    simp [stateAt,stateFrom,trace.completion]
  have opt (i : ℕ) (o : Op) (h : σ[i]?=some o) : ops[i]?=some o.words := by
    change (σ.map Op.words)[i]?=some _
    rw [List.getElem?_map,h]
    rfl
  have invariant (ω : ℕ→BitVec w) (j : ℕ) (limit : j≤σ.length) :
      ∃ v,stateAt R ω [k,s] ops j=some v ∧ I ω j v := by
    induction j with
    | zero => exact initState ω
    | succ i ih =>
      have idx : i<σ.length := by omega
      obtain ⟨a,prior,held⟩:=ih (by omega)
      have actual : σ[i]?=some σ[i] := List.getElem?_eq_getElem idx
      obtain ⟨_,v,_,trace,okay,_,_,_⟩:=step ω i σ[i] a actual held
      refine ⟨v,?_,okay⟩
      rw [stateNext R ω [k,s] ops i (σ[i]).words a (opt _ _ actual) prior,trace.completion]
  have next (ω : ℕ→BitVec w) (i : ℕ) (o : Op) (it : σ[i]?=some o) :
      ∃ (a d : Config w) (t : ℕ) (out : List ℕ),opStart R ω [k,s] ops (i+1)=some (feed a o.words) ∧
        Trace R ω (feed a o.words) d S t ∧ d.output=a.output++out ∧
        OperationResult k (textAt σ i) o out ∧ (ω∈good → (t : ℝ)≤Bound (i+1)) := by
    have below := (List.getElem?_eq_some_iff.mp it).choose
    obtain ⟨a,prior,held⟩:=invariant ω i (by omega)
    obtain ⟨t,d,out,trace,_,output,correct,within⟩:=step ω i o a it held
    refine ⟨a,d,t,out,?_,trace,output,correct,?_⟩
    · simp [opStart,prior,opt _ _ it]
    · exact within
  have start (ω : ℕ→BitVec w) (j : ℕ) (it : j≤σ.length) :
      ∃ (u v : Config w) (t : ℕ),opStart R ω [k,s] ops j=some u ∧ Trace R ω u v S t ∧
        (ω∈good → (t : ℝ)≤Bound j) := by
    cases j with
    | zero =>
      obtain ⟨t,v,trace,_,limited⟩:=init ω
      exact ⟨initConfig w [k,s],v,t,rfl,trace,limited⟩
    | succ i =>
      have idx : i<σ.length := by omega
      obtain ⟨u,v,t,_,given,trace,_,_,limited⟩:=next ω i σ[i] (List.getElem?_eq_getElem idx)
      exact ⟨_,v,t,given,trace,limited⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro ω i κ P out actual result
    obtain ⟨a,d,t,answer,began,trace,printed,correct,_⟩:=next ω i (.qry κ P) actual
    have eq : opOutput R ω [k,s] ops (i+1)=some answer := by
      unfold opOutput
      rw [began]
      change (complete R ω (feed a (Op.qry κ P).words)).map _=some answer
      rw [trace.completion]
      change some (d.output.drop a.output.length)=some answer
      rw [printed,List.drop_left]
    have same := Option.some.inj (result.symm.trans eq)
    exact same ▸ correct
  · filter_upwards with ω j h
    obtain ⟨u,v,t,began,trace,_⟩:=start ω j h
    simp [opTime,began,trace.time]
  · intro ω j h u began x elapsed
    obtain ⟨v,d,t,given,trace,_⟩:=start ω j h
    have eq : u=v := Option.some.inj (began.symm.trans given)
    subst u
    rw [trace.time] at elapsed
    exact trace.space x (ENat.natCast_le_natCast.mp elapsed)
  · refine (measure_mono ?_).trans risk
    intro ω bad accept
    apply bad
    intro j h
    obtain ⟨u,d,t,began,trace,limited⟩:=start ω j h
    refine ⟨u,began,⟨t,trace.time,limited accept⟩,?_⟩
    intro x elapsed
    rw [trace.time] at elapsed
    exact trace.space x (ENat.natCast_le_natCast.mp elapsed)
