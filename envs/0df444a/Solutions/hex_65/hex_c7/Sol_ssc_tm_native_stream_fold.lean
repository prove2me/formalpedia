-- Prove2me | solution 1 for ssc_tm_native_stream_fold
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:47.573411+00:00
-- url     : https://prove2.me/submissions/3be783f7-08e3-437b-aed7-f0caffad0a2b

import Definitions.hex_d3.hex_6d.Def_SscNativeStream

open Ssc Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

/-- Execute a finite-control callback once per item in a serialized stream. Each return
consumes one unit of the unary count. Only the time bound is multiplied by the item count. -/
theorem solution {v} (i : Fin v) (body : Routine (v+3)) {α : Type} (B S H : ℕ)
    (I : List α→Store v→Prop) (xs : List α) (s : Store v) (start : I xs s)
    (fits : ∀ ys t,I ys t → Fits t B) (count : ∀ ys t,I ys t → (t i).length=ys.length)
    (step : ∀ y ys t,I (y::ys) t → ∃ n u,n≤H ∧ body.Returns S (ListRegisterProgram.wordStore t) n (ListRegisterProgram.wordStore u) ∧ I ys u) :
    ∃ n u,n≤(H+3)*xs.length+2 ∧ (Stream.routine i body).Returns (max S ((v+3)*(B+1)+1))
      (ListRegisterProgram.wordStore s) n (ListRegisterProgram.wordStore u) ∧ I [] u := by
  let M := max S ((v+3)*(B+1)+1)
  have walk (ys : List α) (t : Store v) (valid : I ys t) :
      ∃ n u,n≤(H+3)*ys.length+2 ∧ Execution (Stream.parts body) (Stream.route i) M false
        (ListRegisterProgram.wordStore t) n (ListRegisterProgram.wordStore u) ∧ I [] u := by
    induction ys generalizing t with
    | nil =>
      have room := packedSize t (fits [] t valid)
      have cap : (pack (ListRegisterProgram.wordStore t)).length+0+1≤M := (by omega : _≤(v+3)*(B+1)+1).trans (le_max_right ..)
      obtain ⟨n,price,tr⟩ := wordReturns (v:=v) Proc.skip t cap
      have none_ : t i=[] := List.length_eq_zero_iff.mp (count _ _ valid)
      refine ⟨n+1,t,?_,.finish tr (Stream.done_ i t none_),valid⟩
      change n≤0+1 at price; simp; omega
    | cons y ys ih =>
      have room := packedSize t (fits _ t valid)
      have cap : (pack (ListRegisterProgram.wordStore t)).length+0+1≤M := (by omega : _≤(v+3)*(B+1)+1).trans (le_max_right ..)
      obtain ⟨g,hg,guard⟩ := wordReturns (v:=v) Proc.skip t cap
      have live : t i≠[] := by intro h; have c := count _ _ valid; rw [h] at c; simp at c
      obtain ⟨n,u,hn,tr,next⟩ := step y ys t valid
      obtain ⟨m,z,hm,end_,res⟩ := ih u next
      refine ⟨g+1+(n+1+m),z,?_,.next guard (Stream.more i t live) (.next (widen _ tr (le_max_left ..)) rfl end_),res⟩
      change g≤0+1 at hg; rw [List.length_cons,Nat.mul_succ]; omega
  obtain ⟨n,u,hn,trace,j⟩ := walk xs s start
  exact ⟨n,u,hn,linkedReturns trace,j⟩
