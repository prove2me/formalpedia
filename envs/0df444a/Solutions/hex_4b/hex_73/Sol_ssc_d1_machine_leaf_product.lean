-- Prove2me | solution 1 for ssc_d1_machine_leaf_product
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:55.49707+00:00
-- url     : https://prove2.me/submissions/61854ad6-ed68-4129-8092-600e2251cf05

import Definitions.hex_eb.hex_04.Def_SscLeafLedger
import Theorems.hex_09.hex_1f.Thm_ssc_d1_machine_leaf_factor
import Theorems.hex_65.hex_c7.Thm_ssc_tm_native_stream_fold

open Ssc Ssc.D1 Ssc.D1.LeafProduct Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 4096
attribute [local irreducible] LeafProduct.body VertexCall.routine

/-- For a given edge assignment, a finite machine streams the vertices in order and
returns the product in the current coefficient ring. Each vertex's working registers
are reused by its successor, independently of the number of vertices. -/
theorem solution {states} (M : Machine states) : ∃ D : ℕ,∀ {n d k q A b W : ℕ}
    (I : Input) (entry : Entry I) (ev : Evaluates M A b I entry) (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)
    (rows : List (Row n I.left I.right d k)) (x : Fin n→Bool) (tail : List Bool) (init : SampleBlock d k q) (E : ℕ)
    (s : Store LeafProduct.Size) (B : ℕ),
    let low := RingCode.bitVector (p:=q) w
    let ops := RingCode.tower (t:=k) q low
    let c := TapeCodec.block d k q
    let params := CoefficientMachine.parameters d k q low
    let f := fun z row=>ops.mul z (factor I entry w mon q x row)
    0<I.prec → I.ell=k+1 → (A:ℝ)*(I.s:ℝ)^(9/10:ℝ)≤(W:ℝ) → (I.s+(encode I).length+2)^b≤B →
    2≤B → Fits s B → VertexCall.InputWords I w x k q (s ∘ vertex) →
    (∀r∈rows,VertexCall.WellFormed I r.1.length r.2 ∧ VertexCall.exponent W r.2≤E) →
    s (data 0)=tape rows tail → (s counter).length=rows.length → Config params s → s (reg 0)=c.write init →
    ∃ (t : ℕ) (out : Store LeafProduct.Size), t≤(B^D*2^E+3)*rows.length+2 ∧
      (LeafProduct.program M).Returns (max (B^D) ((LeafProduct.Size+3)*(B+1)+1))
        (ListRegisterProgram.wordStore s) t (ListRegisterProgram.wordStore out) ∧
      Fits out B ∧ Preserves s out ∧ Config params out ∧ out counter=[] ∧ out (data 0)=tail ∧ out (reg 0)=c.write (rows.foldl f init) := by
  obtain ⟨D,step⟩ := ssc_d1_machine_leaf_factor M
  refine ⟨D,?_⟩
  intro n d k q A b W I entry ev w mon rows x tail init E s B low ops c params f pos ell wtime size big fit env
    proper input how cfg initial
  let answer := rows.foldl f init
  let State (ys : List (Row n I.left I.right d k)) (a : Store LeafProduct.Size) := Fits a B ∧ Preserves s a ∧ Config params a ∧
    (a counter).length=ys.length ∧ a (data 0)=tape ys tail ∧
    (∀r∈ys,VertexCall.WellFormed I r.1.length r.2 ∧ VertexCall.exponent W r.2≤E) ∧
    ∃z,a (reg 0)=c.write z ∧ ys.foldl f z=answer
  have start : State rows s := ⟨fit,Preserves.refl s,cfg,how,input,proper,init,initial,rfl⟩
  have advance (y : Row n I.left I.right d k) (ys) (a) (h : State (y::ys) a) :
      ∃ t o,t≤B^D*2^E ∧ (body M).Returns (B^D) (ListRegisterProgram.wordStore a) t (ListRegisterProgram.wordStore o) ∧ State ys o := by
    obtain ⟨fits,frame,config_,cnt,stream,cond,z,val,result⟩ := h
    have atHead := cond y (List.mem_cons_self ..)
    have src : a (data 0)=y.2.withPorts y.1++tape ys tail := stream.trans (tapeCons ..)
    obtain ⟨t,o,price,tr,fit_,save_,conf_,count_,more,product⟩ := step I entry ev w mon y x (tape ys tail) z a B
      pos ell wtime size big fits (frame.env env) atHead.1 src config_ val
    have len : (o counter).length=ys.length := by rw [count_,List.length_tail,cnt,List.length_cons]; omega
    have next := fun r (hr : r∈ys)=>cond r (List.mem_cons_of_mem y hr)
    exact ⟨t,o,price.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) atHead.2)),tr,
      fit_,frame.trans save_,conf_,len,more,next,f z y,product,result⟩
  obtain ⟨t,o,price,tr,h⟩ := ssc_tm_native_stream_fold counter (body M) B (B^D) (B^D*2^E) State rows s start
    (fun ys a h=>h.1) (fun ys a h=>h.2.2.2.1) advance
  obtain ⟨fits,frame,conf_,cnt,empty,_,z,acc,result⟩ := h
  have ans : z=answer := result
  exact ⟨t,o,price,tr,fits,frame,conf_,List.length_eq_zero_iff.mp cnt,empty,acc.trans (congrArg c.write ans)⟩
